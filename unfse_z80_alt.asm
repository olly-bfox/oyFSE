; ---------------------------------------------------------------------------
; oyFSE_alt depacker for Z80, sjasmplus syntax
; ---------------------------------------------------------------------------
; LZ77 with adaptive binary models, like upkr or Shrinkler, but the entropy
; coder is binary FSE (tANS): a table lookup instead of a multiplication.
; Differs from oyFSE: better compression, bigger depacker, other format.
; Pack the data with:  oyFSE -alt input output
;
; Usage:
;       ld      ix, packed_data
;       ld      de, destination
;       call    Fse_alt.Unpack          ; returns DE = end of the unpacked data
;
; Before including this file define FSE_WORK: a work area of 1024 bytes aligned
; to 256 bytes. It needs no initialisation and is free afterwards.
; The code is 228 bytes. With DEFINE FSE_SMALL the work area is 960 bytes, but the
; code is 235 bytes and unpacking is about 13% slower. The packed data are the same.
;
; - AF, BC, DE, HL, AF', BC', DE', HL', IX are destroyed; IY is not used.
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
; The first item is a literal without the flag, the last offset is 1 at the start.
;   0 + literal (8 bits, from the high one)
;   1 + repeat flag (only after a literal) + [offset] + length
; Literals, except the first one, are compared with the byte at the last offset:
; while the bits are equal, the model is (previous bits*2 + the next bit of that
; byte) & 255, for previous bits with a leading 1.
; Numbers: 1 for every bit below the highest one, 0, then these bits from the high
; one; the model of a bit depends on its weight. The end = an offset of 17 bits.
;
; Registers while decoding:
;   main set:  HL = model, D = high Tab, E = state, B = high Num, A, C = temporary
;   AF':       A = bit buffer
;   alternate: HL = DE - the last offset, DE = destination, BC = number,
;              C = next bits of the byte at the last offset
;   IX = packed data
; ---------------------------------------------------------------------------
		MODULE	Fse_alt
		ASSERT	(FSE_WORK & 255) == 0
; work area
Tab		EQU	FSE_WORK	; 256 bytes, 8 rows of 32 states
	IFDEF	FSE_SMALL
Lit		EQU	FSE_WORK+#100	; 256 bytes, +1..255: literals
Num		EQU	FSE_WORK+#300	; 192 bytes, other contexts
WorkSize	EQU	960
	ELSE
Num		EQU	FSE_WORK+#100	; 256 bytes, +0, 32, 64...: steps 14 - 2*row; other contexts
Lit		EQU	FSE_WORK+#200	; 256 bytes, +1..255: literals
WorkSize	EQU	1024
	ENDIF
Same		EQU	Lit+#100	; 256 bytes, literals while they are equal to the byte at the last offset
; Num: a number has 16 bits from c_*-31 and 16 flags from c_*+1, see GetNumber
c_Flag		EQU	33		; flag after a match
c_Lit		EQU	46		; flag after a literal
c_Rep		EQU	47		; repeat the last offset, length after that
c_Off		EQU	111		; offset
c_Len		EQU	175		; length

Unpack:		ld	h, d
		ld	l, e
		dec	hl		; the last offset = 1
		exx			; these HL, DE stay in the alternate set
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
		ld	(hl), b		; models of Lit
		inc	h
		ld	(hl), b		; models of Same
		dec	h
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
		ld	de, Tab		; no state yet
	IFNDEF	FSE_SMALL
		ld	b, high Num	; steps
	ENDIF
		ex	af, af'
		ld	hl, Lit+1
		jr	Bits

Literal:	exx
		ld	c, (hl)		; the byte at the last offset
		exx
		ld	hl, Same+1
NextBit:	exx
		sla	c		; CF = expected bit
		exx
		rl	l
		jr	c, Last		; 7 bits are ready
		call	GetBit
		ld	a, l
		rra
		rlca			; bit 0 = the decoded bit
		cp	l
		jr	z, NextBit	; it is equal to the expected one
		ld	l, a
		dec	h		; Lit
Bits:		call	GetBit
		rl	l
		jp	nc, Bits
LastBit:	ld	a, l
		jr	Store
Last:		call	GetBit
		ld	a, l
		rra
		rlca			; bit 0 = the decoded bit
Store:		exx
		ld	(de), a
		inc	de
		inc	hl		; HL = DE - the last offset, always
		exx
		ld	hl, Num+c_Lit
		call	GetBit
		jr	nc, Literal
		call	GetNext		; c_Rep
		jr	c, Length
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
.flags		call	GetNext		; bits 4 and 5 of L are set here
		jr	c, .flags
		res	5, l		; to the bits: L = the last one + 1
.bits		dec	l
		bit	4, l
		jr	z, .end
		call	GetBit
		exx
		rl	c
		rl	b
		exx
		jr	nc, .bits
		pop	hl		; 17 bits = end of data
.end		exx
		ret

Fill:		ld	a, (ix+0)	; the next byte of the stream, CF = 1
		inc	ix
		rla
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
	IFDEF	FSE_SMALL
		add	a, e
		ld	e, a
		ld	a, (de)		; bit 7 = less probable, bits 0-5 = new state
		ld	e, a
		ld	a, (hl)
		rlca
		rlca
		rlca
		rlca
		cpl
		and	14		; 14 - 2*row
		bit	7, e
		jr	nz, .less
	ELSE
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
