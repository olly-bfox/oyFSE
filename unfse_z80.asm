; ---------------------------------------------------------------------------
; oyFSE depacker for Z80, sjasmplus syntax
; ---------------------------------------------------------------------------
; LZ77 with adaptive binary models, like upkr or Shrinkler, but the entropy
; coder is binary FSE (tANS): a table lookup instead of a multiplication.
; Pack the data with:  oyFSE input output
;
; Usage:
;       ld      ix, packed_data
;       ld      de, destination
;       call    Fse.Unpack              ; returns DE = end of the unpacked data
;
; Before including this file define FSE_WORK: a work area of 768 bytes aligned
; to 256 bytes. It needs no initialisation and is free afterwards.
; The code is 180 bytes. With DEFINE FSE_SMALL the work area is 610 bytes, but the
; code is 188 bytes and unpacking is about 14% slower. The packed data are the same.
;
; - AF, BC, DE, HL, AF', BC', DE', HL', IX are destroyed; IY is not used.
;   With FSE_SMALL AF' is not used either.
;   When returning to BASIC restore HL' = #2758.
; - Interrupts may stay on if the handler preserves the registers it uses
;   (the ROM one does).
; - The code does not modify itself and can run from ROM.
; - There is no error checking: corrupted data will overwrite memory.
;
; Format. Bits go from the high one, the first 6 are the initial state (32..63).
; Every model is a byte M = 2*m + s: s = the more probable bit, m = how sure it is,
; row = M >> 5. To decode a bit take T = Tab[row*32 + state]: bit 7 is clear for the
; more probable bit, bits 0-5 are the new state, which is shifted left with bits of
; the stream until bit 5 is set. Then:
;   the more probable bit:  M = M + 14 - 2*row
;   the other one:          M = M - 18 - 2*row, and if it is below zero, M = NOT M
; At the start M = 14 - 2*(low address of the model >> 5).
; The first item is a literal without the flag.
;   0 + literal (8 bits, from the high one)
;   1 + repeat flag (only after a literal) + [offset] + length
; Numbers: 1 + the next bit below the highest one, ..., 0. 16 pairs = the end.
; The length after the repeat flag is up to 32767.
;
; Registers while decoding:
;   main set:  HL = model, D = high Tab, E = state, B = high Num, A, C = temporary
;   AF':       A = bit buffer
;   with FSE_SMALL: B = state, C = bit buffer, D = high Tab, A, E = temporary
;   alternate: HL = DE - the last offset, DE = destination, BC = number
;   IX = packed data
; ---------------------------------------------------------------------------
		MODULE	Fse
		ASSERT	(FSE_WORK & 255) == 0
; work area
Tab		EQU	FSE_WORK	; 256 bytes, 8 rows of 32 states
	IFDEF	FSE_SMALL
Lit		EQU	FSE_WORK+#100	; 256 bytes, +1..255: literals
Num		EQU	FSE_WORK+#200	; 98 bytes, other contexts
WorkSize	EQU	610
	ELSE
Num		EQU	FSE_WORK+#100	; 256 bytes, +0, 32, 64...: steps 14 - 2*row; other contexts
Lit		EQU	FSE_WORK+#200	; 256 bytes, +1..255: literals
WorkSize	EQU	768
	ENDIF
c_Lit		EQU	1		; flag after a literal
c_Rep		EQU	2		; repeat the last offset, length after that
c_Off		EQU	32		; offset
c_Len		EQU	64		; length
c_Flag		EQU	97		; flag after a match

Unpack:		exx			; DE = destination stays in the alternate set
	IFDEF	FSE_SMALL
		ld	hl, FSE_WORK+WorkSize-1
.fill		ld	a, l		; all models: M = 14 - 2*(L >> 5)
		rlca
		rlca
		rlca
		rlca
		cpl
		and	14
		ld	(hl), a
		dec	hl
		ld	a, h
		cp	high Tab
		jr	nz, .fill
		ld	l, 32		; HL = Tab+32, as state = 32..63; L will wrap
	ELSE
		ld	hl, Tab+32	; as state = 32..63; L will wrap
	ENDIF
; state tables: C = 8*probability of the likely symbol,
; E = the first state for it, D = for the other one (+#80)
		ld	de, #8E11
		ld	a, 17*8
.row		ld	c, a
		push	de
	IFNDEF	FSE_SMALL
		ld	a, d
		dec	a
		and	14
		ld	b, a		; B = 14 - 2*(L >> 5): 12, 10 ... 0, 14
		ld	a, c
	ENDIF
.slot
	IFNDEF	FSE_SMALL
		inc	h
		ld	(hl), b		; steps and models of Num
		inc	h
		ld	(hl), b		; models of literals
		dec	h
		dec	h
	ENDIF
		inc	d
		ld	(hl), d
		add	a, c
		jr	nc, .other
		dec	d
		ld	(hl), e
		inc	e
.other		inc	l
		cp	c		; 32 additions of C give A = C again
		jr	nz, .slot
		pop	de
		dec	d
		dec	d
		inc	e
		inc	e
		add	a, 16
		jr	nc, .row
; A = 8 now: a bit buffer with 4 zero bits, they do not change the zero state
	IFDEF	FSE_SMALL
		ld	d, h		; D = high Tab from now on
		ld	bc, #0008	; no state yet
	ELSE
		ld	de, Tab		; no state yet
		ld	b, high Num	; steps
		ex	af, af'
	ENDIF

Literal:	ld	hl, Lit+1
Bits:		call	GetBit
		rl	l
		jp	nc, Bits
		ld	a, l
		exx
		ld	(de), a
		inc	de
		inc	hl		; HL = DE - the last offset, always
		exx
		ld	hl, Num+c_Lit
		call	GetBit
		jr	nc, Literal
	IFDEF	FSE_SMALL
		inc	l
		call	GetBit
	ELSE
		call	GetNext
	ENDIF
		jr	c, Length	; L = c_Rep
Offset:		ld	l, c_Off
		call	GetNumber
		ld	h, d
		ld	l, e
		sbc	hl, bc		; the source of the match
		exx
		ld	l, c_Len
Length:		call	GetNumber
		ldir			; HL = DE - offset again
		exx
		ld	l, c_Flag
		call	GetBit
		jr	nc, Literal
		jr	Offset
; returns BC of the other set (selected), CF = 0

GetNumber:	exx
		ld	bc, 1
		exx
	IFDEF	FSE_SMALL
.next		inc	l
		call	GetBit
		jr	nc, .end
		inc	l
		call	GetBit
	ELSE
.next		call	GetNext
		jr	nc, .end
		call	GetNext
	ENDIF
		exx
		rl	c
		rl	b
		exx
		jr	nc, .next
		pop	hl		; end of data
.end		exx
		ret

Fill:		ld	a, (ix+0)	; the next byte of the stream, CF = 1
		inc	ix
		rla
	IFDEF	FSE_SMALL
		ld	c, a
		jr	Shift.filled

Shift:		sla	c
		jr	z, Fill
.filled		rl	b

; decodes a bit in the context HL -> CF

GetBit:		bit	5, b		; is the state complete?
		jr	z, Shift
		ld	a, (hl)
		and	#E0
		add	a, b
		ld	e, a
		ld	a, (de)		; bit 7 = less probable, bits 0-5 = new state
		ld	b, a
		ld	a, (hl)
		rlca
		rlca
		rlca
		rlca
		cpl
		and	14		; 14 - 2*row
		bit	7, b
		jr	nz, .less
	ELSE
		jr	GetBit.filled

; decodes a bit in the context HL (HL+1 for GetNext) -> CF

GetNext:	inc	l
GetBit:		bit	5, e		; is the state complete?
		jr	nz, .ready
		ex	af, af'
.shift		add	a, a
		jr	z, Fill
.filled		rl	e
		bit	5, e
		jr	z, .shift
		ex	af, af'
.ready		ld	a, (hl)
		and	#E0
		ld	c, a		; row*32
		add	a, e
		ld	e, a
		ld	a, (de)		; bit 7 = less probable, bits 0-5 = new state
		ld	e, a
		add	a, a		; CF = the less probable bit
		ld	a, (bc)		; the step: 14 - 2*row
		jr	c, .less
	ENDIF
		add	a, (hl)
.store		ld	(hl), a
		rra			; CF = the bit
		ret

.less		sub	32		; -18 - 2*row
		add	a, (hl)
		ld	(hl), a
		cpl			; bit 0 = the decoded bit
		jr	nc, .store	; below zero: another bit is more probable now
		rra
		ret
		ENDMODULE
