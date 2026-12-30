// oyFSE: LZ77 + adaptive binary models + binary FSE (tANS)
// two incompatible formats: the default one for unfse_z80.asm, -alt for unfse_z80_alt.asm
// cl /O2 /EHsc /std:c++17 /MT oyFSE.cpp
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <emmintrin.h>                                // SSE2 only: any 64-bit processor will do
#include <intrin.h>
#include <string>
#include <vector>
#include <algorithm>
using namespace std;
typedef unsigned char u8; typedef unsigned u32; typedef unsigned long long u64;

// ---- settings of the search
static int PLACES = 64;     // nearest places to try for every match length
static int KEEP = 128;      // variants of the path kept for every position
const int KMAX = 256;
const int NICE = 64;        // for matches of this length and longer not all lengths are tried,
const int DENSE = 8;        //   only up to this one, then some
const int SKIP = 1024;      // positions inside a match of this length are skipped,
const int TAIL = 64;        //   except for the last ones
const int WINDOW = 65535;

// ---- models: M = 2*m + s, one byte: s = the more probable bit, m = 0..127 = how sure it is; row = M >> 5
//      the more probable bit: M += 14-2*row, the other one: M -= 18+2*row, and if it is below zero, M = ~M
static float price[2][256]; static u8 nextP[2][256];
static void initModels(){
  for(int m=0;m<256;m++){ int k=m>>5,s=m&1,r=17+2*k,u=m-18-2*k;
    nextP[s][m]=(u8)(m+14-2*k); nextP[1-s][m]=(u8)(u<0?~u:u); price[s][m]=-log2f(r/32.f); price[1-s][m]=-log2f(1-r/32.f); } }

struct Ctx{ u8 c[611]; };                             // enough for both formats
static u8 start[611];                                 // start values of the models

// receivers of bits: Price sums prices, Update changes models, Record stores the bits for the coder
struct Price{ const u8*c; float t; void b(int i,int v){ t+=price[v][c[i]]; } int cheap(int i){ return price[1][c[i]]<price[0][c[i]]; } };
struct Update{ u8*c; void b(int i,int v){ c[i]=nextP[v][c[i]]; } };
typedef vector<pair<u8,u8>> Ops;                      // M, bit
struct Record{ u8*c; Ops*o; void b(int i,int v){ o->push_back({c[i],(u8)v}); c[i]=nextP[v][c[i]]; } int cheap(int i){ return price[1][c[i]]<price[0][c[i]]; } };

static inline int lg(u32 v){ int n=0; while(v>>=1)n++; return n; }
enum{ AFTER_LIT=0, AFTER_MATCH=1, START=2 };
template<class X,class T> void head(T&t,bool rep,int pm){ t.b(pm==AFTER_MATCH?X::FLAG2:X::FLAG,1); if(pm!=AFTER_MATCH)t.b(X::REP,rep); }
template<class X,class T> void match(T&t,u32 off,u32 len,bool rep,int pm){ head<X>(t,rep,pm); if(!rep)X::number(t,off,X::OFS); X::number(t,len,rep?X::RLEN:X::LEN); }

// ---- the formats: contexts, their start values, the order of bits
// start values: the depacker fills the pages of models together with the table of steps, so they depend on the address there

// the default one; a number takes 32 contexts: flag, bit, flag, bit... from the highest bit
struct Std{
  enum{ LIT=0, FLAG=0, FLAG2=256, REP=257, OFS=258, LEN=290, RLEN=322, NCTX=354 };
  enum{ HIGH_FIRST=1, OFF0=0, MAXREP=32767 };         // a longer repeated match would use the model at +32
  // literals are at 1..255, the flag at 1, REP at 2, RLEN at 3, OFS at 33, LEN at 65, FLAG2 at 97 (+0, +32... are steps)
  static void initStart(){ auto set=[](int c,int at,int n){ for(int i=0;i<n;i++)start[c+i]=(u8)(14-2*((at+i)>>5)); };
    set(LIT,0,256); set(FLAG,1,1); set(REP,2,1); set(RLEN,3,32); set(OFS,33,32); set(LEN,65,32); set(FLAG2,97,1); }
  template<class T> static void number(T&t,u32 v,int c){ int n=lg(v); for(int i=n-1;i>=0;i--){ t.b(c++,1); t.b(c++,(v>>i)&1); } t.b(c,0); }
  template<class T> static void literal(T&t,const u8*p,int pm,u32){ if(pm!=START)t.b(pm==AFTER_MATCH?FLAG2:FLAG,0); int m=1; for(int i=7;i>=0;i--){ int x=(*p>>i)&1; t.b(LIT+m,x); m=m*2+x; } }
  template<class T> static void finish(T&t,int pm){ head<Std>(t,false,pm); for(int i=0;i<16;i++){ t.b(OFS+2*i,1); int z=t.cheap(OFS+2*i+1); t.b(OFS+2*i+1,z); } }
};

// -alt; a number takes 32 contexts: +2*i = its flag number i, +2*i+1 = its bit with the weight 2^i
// SAME: literals while the byte agrees with the one at the last offset
struct Alt{
  enum{ LIT=0, FLAG=0, SAME=256, FLAG2=512, REP=513, OFS=514, LEN=546, RLEN=578, STOP=610, NCTX=611 };
  enum{ HIGH_FIRST=0, OFF0=1, MAXREP=WINDOW };
  // LIT and SAME take whole pages; in the page of the others a number has its bits from base+16 and its flags from base+48,
  // base = 0: RLEN, 64: OFS, 128: LEN; FLAG2 is at 33, FLAG at 46, REP at 47, STOP (the last flag of the end mark) at 128
  static void initStart(){ auto set=[](int c,int at){ start[c]=(u8)(14-2*(at>>5)); };
    for(int i=0;i<256;i++){ set(LIT+i,i); set(SAME+i,i); } set(FLAG,46); set(REP,47); set(FLAG2,33); set(STOP,128);
    for(int i=0;i<16;i++){ set(RLEN+2*i,48+i); set(RLEN+2*i+1,16+i); set(OFS+2*i,112+i); set(OFS+2*i+1,80+i); set(LEN+2*i,176+i); set(LEN+2*i+1,144+i); } }
  template<class T> static void number(T&t,u32 v,int c){ int n=lg(v); for(int i=0;i<n;i++)t.b(c+2*i,1); t.b(c+2*n,0); for(int i=n;i--;)t.b(c+2*i+1,(v>>i)&1); }
  template<class T> static void literal(T&t,const u8*p,int pm,u32 off){ if(pm!=START)t.b(pm==AFTER_MATCH?FLAG2:FLAG,0); int m=1,e=0; bool same=pm!=START; if(same)e=p[-(int)off]; for(int i=7;i>=0;i--){ int x=(*p>>i)&1,y=(e>>i)&1; t.b(same?SAME+((m*2+y)&255):LIT+m,x); same=same&&x==y; m=m*2+x; } }
  template<class T> static void finish(T&t,int pm){ head<Alt>(t,false,pm); for(int i=0;i<16;i++)t.b(OFS+2*i,1); t.b(STOP,0); for(int i=16;i--;){ int z=t.cheap(OFS+2*i); t.b(OFS+2*i,z); } }
};
// ---- calculations for all the variants at once, by 16; W is a multiple of 16
static inline float hmin(__m128 x){ x=_mm_min_ps(x,_mm_movehl_ps(x,x)); return _mm_cvtss_f32(_mm_min_ss(x,_mm_shuffle_ps(x,x,1))); }
static inline float hmax(__m128 x){ x=_mm_max_ps(x,_mm_movehl_ps(x,x)); return _mm_cvtss_f32(_mm_max_ss(x,_mm_shuffle_ps(x,x,1))); }
static inline int mask16(__m128i a,__m128i b,__m128i c,__m128i d){ return _mm_movemask_epi8(_mm_packs_epi16(_mm_packs_epi32(a,b),_mm_packs_epi32(c,d))); }
static inline int lowest(int z){ unsigned long y; _BitScanForward(&y,z); return (int)y; }
// out = a + p[0] + ... + p[n-1]
static void sum(float*out,const float*a,const float*const*p,int n,int W){ for(int q=0;q<W;q+=16){ __m128 x=_mm_load_ps(a+q),y=_mm_load_ps(a+q+4),z=_mm_load_ps(a+q+8),w=_mm_load_ps(a+q+12);
    for(int i=0;i<n;i++){ const float*r=p[i]+q; x=_mm_add_ps(x,_mm_load_ps(r)); y=_mm_add_ps(y,_mm_load_ps(r+4)); z=_mm_add_ps(z,_mm_load_ps(r+8)); w=_mm_add_ps(w,_mm_load_ps(r+12)); }
    _mm_store_ps(out+q,x); _mm_store_ps(out+q+4,y); _mm_store_ps(out+q+8,z); _mm_store_ps(out+q+12,w); } }
static inline float minSum(const float*a,const float*b,int W){ __m128 x=_mm_set1_ps(1e30f),y=x,z=x,w=x;
  for(int q=0;q<W;q+=16){ x=_mm_min_ps(x,_mm_add_ps(_mm_load_ps(a+q),_mm_load_ps(b+q))); y=_mm_min_ps(y,_mm_add_ps(_mm_load_ps(a+q+4),_mm_load_ps(b+q+4))); z=_mm_min_ps(z,_mm_add_ps(_mm_load_ps(a+q+8),_mm_load_ps(b+q+8))); w=_mm_min_ps(w,_mm_add_ps(_mm_load_ps(a+q+12),_mm_load_ps(b+q+12))); }
  return hmin(_mm_min_ps(_mm_min_ps(x,y),_mm_min_ps(z,w))); }
// the first q with a[q]+b[q] <= m
static inline int whereSum(const float*a,const float*b,float m,int W){ const __m128 v=_mm_set1_ps(m); auto f=[&](int q){ return _mm_castps_si128(_mm_cmple_ps(_mm_add_ps(_mm_load_ps(a+q),_mm_load_ps(b+q)),v)); };
  for(int q=0;q<W;q+=16){ int z=mask16(f(q),f(q+4),f(q+8),f(q+12)); if(z)return q+lowest(z); } return W; }
static inline int whereKey(const u32*k,u32 key,int n){ const __m128i v=_mm_set1_epi32((int)key); auto f=[&](int q){ return _mm_cmpeq_epi32(v,_mm_load_si128((const __m128i*)(k+q))); };
  for(int q=0;q<n;q+=16){ int z=mask16(f(q),f(q+4),f(q+8),f(q+12)); if(z)return q+lowest(z); } return -1; }
static inline int whereMax(const float*c,float m,int n){ const __m128 v=_mm_set1_ps(m); auto f=[&](int q){ return _mm_castps_si128(_mm_cmpge_ps(_mm_load_ps(c+q),v)); };
  for(int q=0;q<n;q+=16){ int z=mask16(f(q),f(q+4),f(q+8),f(q+12)); if(z)return q+lowest(z); } return 0; }
static inline float maxOf(const float*c,int n){ __m128 x=_mm_load_ps(c),y=x,z=x,w=x; for(int q=0;q<n;q+=16){ x=_mm_max_ps(x,_mm_load_ps(c+q)); y=_mm_max_ps(y,_mm_load_ps(c+q+4)); z=_mm_max_ps(z,_mm_load_ps(c+q+8)); w=_mm_max_ps(w,_mm_load_ps(c+q+12)); } return hmax(_mm_max_ps(_mm_max_ps(x,y),_mm_max_ps(z,w))); }

struct Cand{ int off,len,lo; };                       // worth trying for lengths lo..len
// ---- prices of numbers for all the variants at once
struct Numbers{ alignas(16) float end[16][KMAX], bit[2][16][KMAX], part[17][KMAX]; // end[n]: all flags of a number with n bits
  void build(const Ctx*const*st,int Q,int c,int nmax){ for(int b=0;b<Q;b+=16){ const int e=min(b+16,Q); float un[16]={0};
      for(int n=0;n<=nmax;n++)for(int q=b;q<e;q++){ const u8*x=st[q]->c+c+2*n; end[n][q]=un[q-b]+price[0][x[0]]; un[q-b]+=price[1][x[0]]; bit[0][n][q]=price[0][x[1]]; bit[1][n][q]=price[1][x[1]]; } } }
  // the bits of a number in the order they are written, after a leading 1
  template<class X> static u32 order(u32 v){ if(X::HIGH_FIRST)return v; u32 r=1; for(int n=lg(v);n--;v>>=1)r=r*2+(v&1); return r; }
  void rows(u32 v,int n,const float**p)const{ for(int i=0;i<n;i++)p[i]=bit[(v>>(n-1-i))&1][i]; }
  template<class X> void get(u32 v,int W,float*out)const{ const float*p[16]; int n=lg(v); rows(order<X>(v),n,p); sum(out,end[n],p,n,W); }
  // add + the prices of all the offsets, out[KMAX*i]; equal beginnings are summed once
  static int common(u32 a,u32 b){ int n=lg(a); return n!=lg(b)?-1:a==b?n:n-1-lg(a^b); }
  template<class X> void offsets(const vector<Cand>&o,const float*add,int W,float*out){ static vector<u64> s; s.clear(); for(size_t i=0;i<o.size();i++)s.push_back((u64)order<X>(o[i].off)<<32|i); sort(s.begin(),s.end());
    int level[18],top=-1; for(size_t k=0;k<s.size();k++){ const u32 v=(u32)(s[k]>>32); const int n=lg(v),was=k?common((u32)(s[k-1]>>32),v):-1,next=k+1<s.size()?common(v,(u32)(s[k+1]>>32)):-1; const float*p[16]; rows(v,n,p);
      while(top>=0&&level[top]>was)top--; if(top<0){ const float*e=end[n]; sum(part[0],add,&e,1,W); level[top=0]=0; }
      int l=level[top]; if(next>l){ sum(part[next],part[l],p+l,next-l,W); level[++top]=l=next; } sum(out+(size_t)KMAX*(u32)s[k],part[l],p+l,n-l,W); } } };
// ---- match finder: a binary tree of suffixes gives the nearest match of every length,
//      chains of equal strings of several lengths give PLACES nearest matches for them
static const int LV[]={1,2,3,4,5,6,7,8,10,12,16,20,24,32,48,64}; const int NLV=sizeof(LV)/sizeof(*LV);
struct Finder{ const vector<u8>&d; int n; vector<int> root,son,at,le,seen; vector<int> prev[NLV]; vector<Cand> tree;
  Finder(const vector<u8>&d):d(d),n((int)d.size()),root(256,-1),son(2*(size_t)n+2,-1),at(65536,-1),le(65536,0),seen(65536,-1){
    if(PLACES<2)return; const u64 M=0x9E3779B97F4A7C15ull; vector<u64> h(n+1,0); for(int i=0;i<n;i++)h[i+1]=h[i]*M+d[i]+1; vector<int> last(1<<17);
    for(int k=0;k<NLV;k++){ int L=LV[k]; u64 pw=1; for(int i=0;i<L;i++)pw*=M; prev[k].assign(n,-1); fill(last.begin(),last.end(),-1); for(int i=0;i+L<=n;i++){ int z=(int)(((h[i+L]-h[i]*pw)*M)>>47); prev[k][i]=last[z]; last[z]=i; } } }
  int length(int i,int off,int l){ if(at[off]>=0&&le[off]>i-at[off])return le[off]-(i-at[off]); while(i+l<n&&l<WINDOW&&d[i+l]==d[i+l-off])l++; at[off]=i; le[off]=l; return l; }
  void insert(int i){ tree.clear(); int j=root[d[i]]; root[d[i]]=i; int *gt=&son[2*(size_t)i+1],*lt=&son[2*(size_t)i],a=0,b=0,best=0,lim=min(n-i,WINDOW);
    for(;;){ if(j<0||i-j>WINDOW){ *gt=*lt=-1; break; } int l=length(i,i-j,min(a,b)); if(l>best){ tree.push_back({i-j,l,best+1}); best=l; }
      if(l>=lim){ *lt=son[2*(size_t)j]; *gt=son[2*(size_t)j+1]; break; }
      if(d[j+l]<d[i+l]){ *lt=j; lt=&son[2*(size_t)j+1]; j=*lt; b=l; } else { *gt=j; gt=&son[2*(size_t)j]; j=*gt; a=l; } } }
  void collect(int i,int first,vector<Cand>&o){ o.clear(); if(PLACES>1)for(int k=0;k<NLV;k++){ int L=LV[k],got=0,steps=0; if(k+1<NLV&&LV[k+1]<=first)continue; for(int j=prev[k][i];j>=0&&i-j<=WINDOW&&got<PLACES&&steps<PLACES*4;j=prev[k][j],steps++){ int off=i-j,l=length(i,off,0); if(l<L)continue; got++; if(seen[off]!=i){ seen[off]=i; o.push_back({off,l,k?LV[k-1]+1:1}); } } }
    for(auto&t:tree)if(seen[t.off]!=i)o.push_back(t); } };

// lengths worth trying: all short ones, then 2^k-1, 2^k, the last few and (for medium matches) every 32nd
static inline int nextLen(int l,int ml){ if(l>=ml-3||l<(ml>=NICE?DENSE:40))return l+1; int p=ml>=NICE?4:64; while(p-1<=l)p*=2; int r=l>=p/2?p-1:p/2; r=min(r,ml-3); if(ml<=1024&&ml<NICE)r=min(r,ml-(ml-l-1)/32*32); return max(r,l+1); }

// ---- optimal parsing: up to KEEP cheapest paths to every position, each with its own models
struct Step{ int from; u32 off,len; Ctx*st; int ref; u8 idx,pm,rep; };  // len=0: literal
struct Seq{ u32 len,off; bool rep; };
template<class X> static void parse(const vector<u8>&d,Ops&ops){
  const int n=(int)d.size(), K=(KEEP+15)&~15;
  vector<Step> A((size_t)(n+1)*K); vector<__m128> costV((size_t)(n+1)*K/4,_mm_set1_ps(-1e30f)); float*C=(float*)costV.data(); vector<__m128i> keyV((size_t)(n+1)*K/4,_mm_set1_epi32(-1)); u32*key=(u32*)keyV.data();
  vector<int> cnt(n+1,0); vector<float> worst(n+1,1e30f);
  vector<Ctx*> pool,all; auto get=[&]{ if(pool.empty()){ Ctx*c=(Ctx*)malloc(sizeof(Ctx)); all.push_back(c); return c; } Ctx*c=pool.back(); pool.pop_back(); return c; };
  auto drop=[&](size_t z){ Step&s=A[(size_t)A[z].from*K+A[z].idx]; s.ref--; };
  auto rel=[&](Step&s){ if(s.st&&s.ref<=0){ pool.push_back(s.st); s.st=0; } };
  auto add=[&](int to,float cost,int from,int idx,u32 off,u32 len,int pm,bool rep){ if(cost>=worst[to])return; const size_t b=(size_t)to*K; float*c=C+b; u32*k=key+b,me=off*4+pm; const int have=cnt[to]; int pos=whereKey(k,me,have); bool again=have==K;
    if(pos>=0){ if(c[pos]<=cost)return; again=again&&c[pos]>=worst[to]; drop(b+pos); } else if(have<K){ pos=cnt[to]++; again=pos==K-1; } else { pos=whereMax(c,worst[to],K); drop(b+pos); }
    c[pos]=cost; k[pos]=me; A[b+pos]={from,off,len,0,0,(u8)idx,(u8)pm,(u8)rep}; A[(size_t)from*K+idx].ref++;
    if(again)worst[to]=maxOf(c,K); };
  A[0]={-1,X::OFF0,0,0,0,0,START,0}; C[0]=0; key[0]=START; cnt[0]=1;
  Finder F(d); vector<Cand> cand; static Numbers no,nl; alignas(16) static float hd[KMAX],lp[65][KMAX],w[64][KMAX],lx[KMAX]; const Ctx*st[KMAX]; vector<__m128> sums;
  int skipTo=0;
  for(int i=0;i<=n;i++){ Step*a=&A[(size_t)i*K]; const int Q=cnt[i]; if(i<n)F.insert(i);
    if(i<skipTo){ for(int q=0;q<Q;q++){ Step&f=A[(size_t)a[q].from*K+a[q].idx]; f.ref--; rel(f); } continue; }
    // models of every variant: a copy of the models it came from; the last one to need them takes them without copying
    for(int q=0;q<Q;q++){ Step&s=a[q]; if(s.from<0){ s.st=get(); st[q]=s.st; memcpy(s.st->c,start,X::NCTX); continue; }
      Step&f=A[(size_t)s.from*K+s.idx]; if(--f.ref>0){ s.st=get(); memcpy(s.st->c,f.st->c,X::NCTX); } else { s.st=f.st; f.st=0; } st[q]=s.st; Update u{s.st->c}; if(!s.len)X::literal(u,&d[s.from],f.pm,f.off); else match<X>(u,s.off,s.len,s.rep,f.pm); }
    if(i==n)break;
    const float*cost=C+(size_t)i*K; int maxl=F.tree.empty()?0:F.tree.back().len; const bool jump=maxl>=SKIP; const int first=jump?maxl-TAIL:1; if(jump)skipTo=i+first;
    if(!jump)for(int q=0;q<Q;q++){ Price t{st[q]->c,cost[q]}; X::literal(t,&d[i],a[q].pm,a[q].off); add(i+1,t.t,i,q,a[q].off,0,AFTER_LIT,false); }
    // the last offset again
    for(int q=0;q<Q;q++)if(a[q].pm==AFTER_LIT&&a[q].off){ int off=a[q].off,ml=min(F.length(i,off,0),(int)X::MAXREP); if(ml<first)continue; const u8*c=st[q]->c; Price h{c,cost[q]}; head<X>(h,true,AFTER_LIT);
      for(int l=first;l<=ml;l=jump?l+1:nextLen(l,ml)){ Price t=h; X::number(t,l,X::RLEN); add(i+l,t.t,i,q,off,l,AFTER_MATCH,true); } }
    if(!maxl){ for(int q=0;q<Q;q++)rel(a[q]); continue; }
    // matches with a new offset
    F.collect(i,first,cand); size_t nc=0; for(auto&c:cand){ c.lo=max(first,c.lo); if(c.lo<=c.len)cand[nc++]=c; } cand.resize(nc); const int W=(Q+15)&~15; int mo=1; for(auto&c:cand)mo=max(mo,c.off);
    for(int q=0;q<Q;q++){ Price t{st[q]->c,cost[q]}; head<X>(t,false,a[q].pm); hd[q]=t.t; } for(int q=Q;q<W;q++)hd[q]=1e30f;
    no.build(st,Q,X::OFS,lg(mo)); nl.build(st,Q,X::LEN,lg(maxl));
    if(!jump){ const int m=min(maxl,64); for(int q=0;q<W;q++)w[0][q]=0; for(int k=0;(1<<k)<=m;k++){ int z=1<<k; for(int x=0;x<z&&z+x<=m;x++){ const float*e=nl.end[k]; sum(lp[z+x],w[x],&e,1,W); for(int q=Q;q<W;q++)lp[z+x][q]=0; }
      if(2*z<=min(m,63))for(int x=z;x--;){ const int x0=X::HIGH_FIRST?2*x:x,x1=X::HIGH_FIRST?2*x+1:z+x; for(int q=0;q<W;q+=4){ __m128 y=_mm_load_ps(w[x]+q); _mm_store_ps(w[x1]+q,_mm_add_ps(y,_mm_load_ps(nl.bit[1][k]+q))); _mm_store_ps(w[x0]+q,_mm_add_ps(y,_mm_load_ps(nl.bit[0][k]+q))); } } } }
    if(sums.size()<nc*(KMAX/4))sums.resize(nc*(KMAX/4)); no.offsets<X>(cand,hd,W,(float*)sums.data()); const float*base=(const float*)sums.data();
    for(auto&c:cand){ for(int l=c.lo;l<=c.len;l=jump?l+1:nextLen(l,c.len)){ const float*p; if(l<=64&&!jump)p=lp[l]; else { nl.get<X>(l,W,lx); for(int q=Q;q<W;q++)lx[q]=0; p=lx; }
        float m=minSum(base,p,W); if(m<worst[i+l])add(i+l,m,i,min(whereSum(base,p,m,W),Q-1),c.off,l,AFTER_MATCH,false); } base+=KMAX; }
    for(int q=0;q<Q;q++)rel(a[q]);
  }
  int b=0; float bc=1e30f; for(int q=0;q<cnt[n];q++){ Price t{A[(size_t)n*K+q].st->c,C[(size_t)n*K+q]}; X::finish(t,A[(size_t)n*K+q].pm); if(t.t<bc){ bc=t.t; b=q; } }
  vector<Seq> o; for(int p=n,q=b;p>0;){ Step&s=A[(size_t)p*K+q]; o.push_back({s.len,s.off,s.rep!=0}); q=s.idx; p=s.from; } reverse(o.begin(),o.end()); for(auto c:all)free(c);
  Ctx c; memcpy(c.c,start,X::NCTX); Record r{c.c,&ops}; int pm=START,pos=0; u32 off=X::OFF0; for(auto&s:o){ if(!s.len){ X::literal(r,&d[pos++],pm,off); pm=AFTER_LIT; } else { match<X>(r,s.off,s.len,s.rep,pm); pos+=s.len; pm=AFTER_MATCH; off=s.off; } } X::finish(r,pm); }
// ---- FSE: 8 rows of 32 states; the more probable symbol has 17/32, 19/32 ... 31/32;
//      bit 7 = the more probable symbol, others = the new state before shifts
static u8 T[256];
static inline int row(int m){ return m>>5; }
static void initTables(){ for(int k=0;k<8;k++){ int r=17+2*k,e=r,n0=r,n1=32-r; for(int x=0;x<32;x++){ e+=r; if(e>=32){ e-=32; T[k*32+x]=(u8)(128|n0++); } else T[k*32+x]=(u8)n1++; } } }
static vector<u8> encode(const Ops&ops){ static u8 enc[8][2][64]; for(int r=0;r<8;r++)for(int x=0;x<32;x++)enc[r][T[r*32+x]>>7][T[r*32+x]&63]=(u8)x; vector<u8> bits; int x=32;
  for(size_t i=ops.size();i--;){ int p=ops[i].first,r=row(p),s=(p&1)==ops[i].second,f=s?17+2*r:15-2*r; while(x>=2*f){ bits.push_back(x&1); x>>=1; } x=32+enc[r][s][x]; } for(int i=0;i<6;i++){ bits.push_back(x&1); x>>=1; }
  reverse(bits.begin(),bits.end()); vector<u8> y((bits.size()+7)/8,0); for(size_t z=0;z<bits.size();z++)if(bits[z])y[z>>3]|=128>>(z&7); return y; }
// ---- independent decoders of the final file; the models are at the same addresses as in the depackers
struct Decoder{ const vector<u8>&f; size_t p=0; int x=0; vector<int> lit,same,oth;
  Decoder(const vector<u8>&f):f(f),lit(256){ for(int i=0;i<256;i++)lit[i]=14-2*(i>>5); same=oth=lit; }
  int rb(){ if(p/8>=f.size())return 0; int b=f[p/8]>>(7-p%8)&1; p++; return b; }
  int bit(int&c){ while(x<32)x=x*2+rb(); int e=T[row(c)*32+x-32],s=(e>>7)?c&1:1-(c&1),r=row(c); x=e&63; if(s==(c&1))c+=14-2*r; else { c-=18+2*r; if(c<0)c=~c; } return s; } };
template<class X> static bool unpack(const vector<u8>&f,vector<u8>&o);
template<> bool unpack<Std>(const vector<u8>&f,vector<u8>&o){ Decoder z(f); auto&oth=z.oth;
  auto num=[&](int b)->u32{ u32 v=1; while(z.bit(oth[++b])){ v=v*2+z.bit(oth[++b]); if(v>65535)return 0; } return v; };
  o.clear(); u32 off=0,l; for(;;){ int m=1; while(m<256)m=m*2+z.bit(z.lit[m]); o.push_back((u8)m); if(!z.bit(oth[1]))continue;
    bool rep=z.bit(oth[2]); do{ if(rep)l=num(2); else { off=num(32); if(!off)return true; l=num(64); } if(!l||!off||off>o.size()||o.size()>(1<<24))return false; while(l--)o.push_back(o[o.size()-off]); rep=false; }while(z.bit(oth[97])); } }
template<> bool unpack<Alt>(const vector<u8>&f,vector<u8>&o){ Decoder z(f); auto&oth=z.oth;
  auto num=[&](int b)->u32{ u32 v=1; int n=0; while(z.bit(oth[b+48+n]))if(++n==16)return 0; while(n--)v=v*2+z.bit(oth[b+16+n]); return v; };
  o.clear(); u32 off=1,l; for(;;){ int m=1,e=o.empty()?0:o[o.size()-off]; bool same=!o.empty(); for(int i=7;i>=0;i--){ int y=(e>>i)&1,x=z.bit(same?z.same[(m*2+y)&255]:z.lit[m]); same=same&&x==y; m=m*2+x; } o.push_back((u8)m); if(!z.bit(oth[46]))continue;
    bool rep=z.bit(oth[47]); do{ if(rep)l=num(0); else { off=num(64); if(!off)return true; l=num(128); } if(!l||!off||off>o.size()||o.size()>(1<<24))return false; while(l--)o.push_back(o[o.size()-off]); rep=false; }while(z.bit(oth[33])); } }

template<class X> static bool pack(const vector<u8>&d,vector<u8>&y){ initModels(); X::initStart(); initTables(); Ops ops; parse<X>(d,ops); y=encode(ops); vector<u8> t; return unpack<X>(y,t)&&t==d; }

static void help(){ puts(
  "oyFSE: LZ77 + adaptive binary FSE (tANS) packer for Z80\n"
  "\n"
  "Usage: oyFSE [-alt] input [output]\n"
  "\n"
  "  -alt    pack in the oyFSE_alt format: usually 2-5% smaller, but the depacker\n"
  "          is longer, slower and needs more memory\n"
  "  -h      show this help\n"
  "\n"
  "If the output name is omitted, \".oyf\" is added to the input name.\n"
  "\n"
  "The two formats are NOT compatible, each one needs its own depacker:\n"
  "  default   unfse_z80.asm        180 bytes,  768 bytes of work memory\n"
  "  -alt      unfse_z80_alt.asm    228 bytes, 1024 bytes of work memory\n"
  "\n"
  "Examples:\n"
  "  oyFSE picture.scr              default format, writes picture.scr.oyf\n"
  "  oyFSE -alt picture.scr p.oyf   oyFSE_alt format, writes p.oyf"); }

int main(int c,char**v){ bool alt=false; vector<const char*> a; // names, then for experiments: PLACES, KEEP
  for(int i=1;i<c;i++){ const char*s=v[i]; if(s[0]!='-'){ a.push_back(s); continue; } if(!strcmp(s,"-alt"))alt=true; else if(!strcmp(s,"-h")||!strcmp(s,"--help")){ help(); return 0; } else { printf("unknown option %s, use -h for help\n",s); return 1; } }
  if(a.empty()){ help(); return 1; } if(a.size()>4){ puts("too many parameters, use -h for help"); return 1; }
  const string in=a[0],out=a.size()>1?a[1]:in+".oyf";
  FILE*f=fopen(in.c_str(),"rb"); if(!f){ printf("cannot open %s\n",in.c_str()); return 1; } vector<u8> d,y; int ch; while((ch=getc(f))!=EOF)d.push_back((u8)ch); fclose(f);
  if(d.empty()){ puts("the file is empty"); return 1; } if(d.size()>(1<<20)){ puts("the file is too big (1 MB max)"); return 1; }
  if(d.size()>131072)KEEP=16; if(a.size()>2)PLACES=max(1,atoi(a[2])); if(a.size()>3)KEEP=min(max(8,atoi(a[3])),KMAX-8);
  if(!(alt?pack<Alt>(d,y):pack<Std>(d,y))){ puts("internal error: verification failed"); return 1; }
  f=fopen(out.c_str(),"wb"); if(!f||fwrite(y.data(),1,y.size(),f)!=y.size()||fclose(f)){ printf("cannot write %s\n",out.c_str()); return 1; } printf("%s: %zu -> %zu%s\n",in.c_str(),d.size(),y.size(),alt?" (alt)":""); return 0; }