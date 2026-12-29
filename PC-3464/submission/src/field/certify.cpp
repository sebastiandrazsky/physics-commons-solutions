// Deterministic certificate of the 5D Einstein-Maxwell-Chern-Simons equations for the ring family.
// One templated routine residuals<T>() writes every equation as a polynomial expression (only + - *, no division).
// It is instantiated with three number types:
//   Deg : degree in (u,v,w,m,q,c,b)      (+ -> max, * -> sum)          => size of the grid
//   Ht  : L1 norm of the coefficients    (+,- -> +, * -> *)            => how many primes
//   Mod : integers modulo a prime (Montgomery form)                    => evaluation on the grid
// Usage:  certify bounds
//         certify run <prime 0|1> <w-node from> <w-node to> [sigma=+1|-1] [poly index, term index: add 1 to that coefficient]
//         certify bad ...   the same as run, but stops after the first w-node (used for the controls)
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <cstring>
#include <string>
#include <vector>
#include <map>
#include <chrono>
typedef unsigned __int128 u128; typedef uint64_t u64; typedef __int128 i128;
enum {X,NPP,NSS,NPS,NTP,NTS,AT0,AP,AS,NTT,AL,GTT,GTP,GTS,GPP,GPS,GSS,RT,RP,RS,PT,NPOLY};
static const char*PN[NPOLY]={"X","Npp","Nss","Nps","Ntp","Nts","at","ap","as","ntt","alphat","Gtt","Gtp","Gts","Gpp","Gps","Gss","rt","rp","rs","ptilde"};
static const int NRES=27;
static const char*RN[NRES]={"A1","A2^t","A2^p","A2^s","A3_t^t","A3_t^p","A3_t^s","A3_p^t","A3_p^p","A3_p^s","A3_s^t","A3_s^p","A3_s^s","A4","A5",
 "Max^t","Max^p","Max^s","Ein_t^p","Ein_t^s","Ein_p^p","Ein_p^s","Ein_s^p","Ein_s^s","Ein_uv","Ein_uu-vv","Ein_uu+vv"};

// ---------------------------------------------------------------- number types
struct Deg{ int d[7]; bool z; Deg():z(true){memset(d,0,sizeof d);} static Deg c(long k){Deg r; r.z=(k==0); return r;} };
inline Deg operator+(const Deg&a,const Deg&b){ if(a.z)return b; if(b.z)return a; Deg r; r.z=false; for(int i=0;i<7;i++) r.d[i]=a.d[i]>b.d[i]?a.d[i]:b.d[i]; return r;}
inline Deg operator-(const Deg&a,const Deg&b){return a+b;}
inline Deg operator*(const Deg&a,const Deg&b){ Deg r; if(a.z||b.z)return r; r.z=false; for(int i=0;i<7;i++) r.d[i]=a.d[i]+b.d[i]; return r;}
struct Ht{ u128 h; Ht():h(0){} static Ht c(long k){Ht r; r.h=k<0?-k:k; return r;} };
inline Ht operator+(const Ht&a,const Ht&b){Ht r; r.h=a.h+b.h; if(r.h<a.h){puts("overflow");exit(3);} return r;}
inline Ht operator-(const Ht&a,const Ht&b){return a+b;}
inline Ht operator*(const Ht&a,const Ht&b){Ht r; if(a.h==0||b.h==0)return r; r.h=a.h*b.h; if(r.h/a.h!=b.h){puts("overflow");exit(3);} return r;}
static u64 P,NI,R2;                       // modulus < 2^61, -P^{-1} mod 2^64, 2^128 mod P
struct Mod{ u64 x; static Mod c(long k); };
static inline u64 redc(u128 t){ u64 m=(u64)t*NI; u64 r=(u64)((t+(u128)m*P)>>64); return r>=P?r-P:r; }   // t < P*2^64
inline Mod operator+(Mod a,Mod b){u64 s=a.x+b.x; return Mod{s>=P?s-P:s};}
inline Mod operator-(Mod a,Mod b){return Mod{a.x>=b.x?a.x-b.x:a.x+P-b.x};}
inline Mod operator*(Mod a,Mod b){return Mod{redc((u128)a.x*b.x)};}
static Mod toM(i128 k){ i128 r=k%(i128)P; if(r<0) r+=P; return Mod{redc((u128)(u64)r*R2)}; }
static Mod SMALL[64];                     // -32..31
inline Mod Mod::c(long k){ return SMALL[k+32]; }

// ---------------------------------------------------------------- the equations
template<class T> struct In{ T u,v,w,m,b; T f[NPOLY], d[2][NPOLY], dd[2][NPOLY]; };   // d[0]=d/du, d[1]=d/dv, dd[0]=d2/du2, dd[1]=d2/dv2

template<class T> void residuals(const In<T>&I,int sigma,T*res){
  auto C=[](long k){return T::c(k);};
  const T one=C(1);
  const T *f=I.f; const T X_=f[X];
  const T s=I.u-I.v, s2=s*s, s3=s2*s;
  // quartic g(z)=(z^2+(w-2)z+1)(m^2 z^2-(1+m^2-m^2 w)z+1) at z=u and z=v with two derivatives
  const T mm=I.m*I.m, k1=I.w-C(2), k2=one+mm-mm*I.w;
  T g[2],g1[2],g2[2]; const T z[2]={I.u,I.v};
  for(int i=0;i<2;i++){ T a=z[i]*z[i]+k1*z[i]+one, a1=C(2)*z[i]+k1, b=mm*z[i]*z[i]-k2*z[i]+one, b1=C(2)*mm*z[i]-k2;
    g[i]=a*b; g1[i]=a1*b+a*b1; g2[i]=C(2)*b+C(2)*(a1*b1)+C(2)*(mm*a); }
  const T G=g[0]*g[1], XX=X_*X_;
  const int AI[3]={AL,AP,AS}, RI[3]={RT,RP,RS};
  const int NI_[3][3]={{NTT,NTP,NTS},{NTP,NPP,NPS},{NTS,NPS,NSS}};
  const int GI[3][3]={{GTT,GTP,GTS},{GTP,GPP,GPS},{GTS,GPS,GSS}};
  #define A_(m) f[AI[m]]
  #define R_(m) f[RI[m]]
  #define N_(m,n) f[NI_[m][n]]
  #define H_(m,n) f[GI[m][n]]
  int k=0;
  // ---- algebraic relations
  res[k++]=f[AT0]-(one-I.b*I.b)*f[AL]-I.b*X_;                                                                  // A1
  res[k++]=f[NTT]*A_(0)+s2*(N_(0,1)*A_(1)+N_(0,2)*A_(2))-X_*R_(0);                                               // A2
  for(int a=1;a<3;a++) res[k++]=N_(a,0)*A_(0)+N_(a,1)*A_(1)+N_(a,2)*A_(2)-X_*R_(a);
  const T XXG=XX*G;
  res[k++]=H_(0,0)*f[NTT]+s2*(H_(0,1)*N_(0,1)+H_(0,2)*N_(0,2))-A_(0)*R_(0)-XXG;                                  // A3
  for(int a=1;a<3;a++) res[k++]=H_(0,0)*N_(0,a)+H_(0,1)*N_(1,a)+H_(0,2)*N_(2,a)-A_(0)*R_(a);
  for(int b=1;b<3;b++){
    res[k++]=H_(b,0)*f[NTT]+H_(b,1)*N_(1,0)+H_(b,2)*N_(2,0)-A_(b)*R_(0);
    for(int a=1;a<3;a++){ T r=s2*(H_(b,0)*N_(0,a)-A_(b)*R_(a))+H_(b,1)*N_(1,a)+H_(b,2)*N_(2,a); if(a==b) r=r-XXG; res[k++]=r; } }
  res[k++]=A_(0)*R_(0)+s2*(A_(1)*R_(1)+A_(2)*R_(2))-X_*f[PT];                                                    // A4
  res[k++]=f[NTT]*(N_(1,1)*N_(2,2)-N_(1,2)*N_(1,2))                                                              // A5
     -s2*(N_(0,1)*(N_(0,1)*N_(2,2)-N_(1,2)*N_(0,2))-N_(0,2)*(N_(0,1)*N_(1,2)-N_(1,1)*N_(0,2)))-XXG*(G*X_);
  // ---- currents  S^n_i = N^{nk} d_i a_k - r^n d_i X,   J^a_u=-S/(g(v)X^2), J^a_v=S/(g(u)X^2)  (n=t: extra 1/s^2)
  T S[3][2],dS[3][2];
  for(int i=0;i<2;i++){ const T*d=I.d[i],*dd=I.dd[i]; const T e=C(i==0?1:-1);          // e = d_i s
    for(int a=1;a<3;a++){
      T p=C(0),q=C(0);
      for(int c=0;c<3;c++){ int n=NI_[a][c]; p=p+f[n]*d[AI[c]]; q=q+d[n]*d[AI[c]]+f[n]*dd[AI[c]]; }
      S[a][i]=p-f[RI[a]]*d[X]; dS[a][i]=q-d[RI[a]]*d[X]-f[RI[a]]*dd[X]; }
    T p=C(0),q=C(0);
    for(int c=1;c<3;c++){ int n=NI_[0][c]; p=p+f[n]*d[AI[c]]; q=q+d[n]*d[AI[c]]+f[n]*dd[AI[c]]; }
    S[0][i]=f[NTT]*d[AL]+s2*p-f[RT]*d[X];
    dS[0][i]=d[NTT]*d[AL]+f[NTT]*dd[AL]+C(2)*e*s*p+s2*q-d[RT]*d[X]-f[RT]*dd[X]; }
  // ---- Maxwell-Chern-Simons:  d_i J^{n,i} = 2 sigma eps^{npq} d_u A_p d_v A_q
  const T *du=I.d[0],*dv=I.d[1];
  for(int n=0;n<3;n++){ int p=AI[(n+1)%3], q=AI[(n+2)%3];
    T ep=X_*(du[p]*dv[q]-du[q]*dv[p])-dv[X]*(du[p]*f[q]-du[q]*f[p])-du[X]*(f[p]*dv[q]-f[q]*dv[p]);
    T cu=X_*dS[n][0]-C(2)*du[X]*S[n][0], cv=X_*dS[n][1]-C(2)*dv[X]*S[n][1];
    if(n==0) res[k++]=C(0)-g[0]*(s*cu-C(2)*X_*S[0][0])+g[1]*(s*cv+C(2)*X_*S[0][1])-C(2*sigma)*G*s3*ep;
    else     res[k++]=C(0)-g[0]*cu+g[1]*cv-C(2*sigma)*G*ep; }
  // ---- Q_ij :  g^{pq} d_iA_p d_jA_q = Q_ij/(G X^3)
  T Q[3];                                                    // uu, vv, uv
  { T ar[2]; for(int i=0;i<2;i++) ar[i]=I.d[i][AL]*f[RT]+s2*(I.d[i][AP]*f[RP]+I.d[i][AS]*f[RS]);
    for(int h=0;h<3;h++){ int i=h==1?1:0,j=h==0?0:1; const T*di=I.d[i],*dj=I.d[j];
      T t=C(0);
      for(int a=1;a<3;a++){ t=t+N_(0,a)*(di[AL]*dj[AI[a]]+di[AI[a]]*dj[AL]); for(int c=1;c<3;c++) t=t+N_(a,c)*(di[AI[a]]*dj[AI[c]]); }
      Q[h]=f[NTT]*(di[AL]*dj[AL])+s2*t-di[X]*ar[j]-dj[X]*ar[i]+di[X]*dj[X]*f[PT]; } }
  // ---- Einstein, Killing block, columns a=phi,psi
  const T sg1=s*(g1[0]+g1[1]);
  const T B4=XX*(C(6)*(g[0]-g[1])-C(4)*sg1+s2*(g2[0]-g2[1]))+s2*(X_*(g1[0]*du[X]-g1[1]*dv[X]))
     +s2*(g[0]*(X_*I.dd[0][X]-du[X]*du[X])-g[1]*(X_*I.dd[1][X]-dv[X]*dv[X]))-C(2)*(s*X_)*(g[0]*du[X]+g[1]*dv[X]);
  // B4 = s^4 X^2 d_i(W^{ii} d_i ln(s^2/(G X)))
  const T DG=G*X_*B4+s2*(g[1]*Q[1]-g[0]*Q[0]);
  for(int m=0;m<3;m++) for(int a=1;a<3;a++){
    T tot=C(0);
    for(int i=0;i<2;i++){ const T*d=I.d[i],*dd=I.dd[i]; const T e2=C(i==0?2:-2);
      const int am=AI[m];
      T sour=f[am]*dS[a][i]-C(2)*(d[am]*S[a][i]);
      T rho,drho,part;
      if(m==0){
        rho=C(0)-f[am]*d[RI[a]]; drho=C(0)-d[am]*d[RI[a]]-f[am]*dd[RI[a]];
        for(int c=0;c<3;c++){ int n=NI_[c][a],h=GI[0][c]; rho=rho+f[h]*d[n]; drho=drho+d[h]*d[n]+f[h]*dd[n]; }
        part=sour+X_*drho-C(2)*(d[X]*rho);
      }else{
        int n0=NI_[0][a],h0=GI[m][0];
        rho=f[h0]*d[n0]-f[am]*d[RI[a]]; drho=d[h0]*d[n0]+f[h0]*dd[n0]-d[am]*d[RI[a]]-f[am]*dd[RI[a]];
        T kap=C(0),dkap=C(0);
        for(int c=1;c<3;c++){ int n=NI_[c][a],h=GI[m][c]; kap=kap+f[h]*d[n]; dkap=dkap+d[h]*d[n]+f[h]*dd[n]; }
        part=s3*sour+X_*(s3*drho+s*dkap-e2*kap)-C(2)*(d[X]*(s3*rho+s*kap));
      }
      tot = i==0 ? tot+g[0]*part : tot-g[1]*part; }
    if(m==a) tot=s*tot-DG;
    res[k++]=tot; }
  // ---- Einstein, (u,v) block
  // TR_ij = s^2 tr(d_iH d_jM)
  auto TR=[&](int i,int j){ const T*di=I.d[i],*dj=I.d[j]; const T e2i=C(i==0?2:-2), e2j=C(j==0?2:-2);
    auto DN=[&](int n){ return e2i*f[n]+s*di[n]; };
    T t1=di[NTT]*(dj[AL]*f[AL]), t2=C(0), t3=C(0), t4=C(0), t5=C(0);
    for(int a=1;a<3;a++){ T D0=DN(NI_[0][a]); int aa=AI[a];
      t2=t2+D0*(dj[AL]*f[aa]+dj[aa]*f[AL]); t3=t3+D0*f[GI[0][a]]; t5=t5+D0*dj[GI[0][a]];
      for(int c=1;c<3;c++){ T D1=DN(NI_[a][c]); int h=GI[a][c];
        t2=t2+D1*(dj[aa]*f[AI[c]]); t4=t4+D1*f[h]; } }
    T t6=C(0); for(int a=1;a<3;a++) for(int c=1;c<3;c++) t6=t6+DN(NI_[a][c])*(s*dj[GI[a][c]]-e2j*f[GI[a][c]]);
    T aHa=t1+s*t2;
    T sHG=s*(di[NTT]*f[GTT])+C(2)*(s2*t3)+t4;                      // s tr(d_iH Gamma)
    T s2HG=s2*(di[NTT]*dj[GTT])+C(2)*(s3*t5)+t6;                   // s^2 tr(d_iH d_jGamma)
    return C(0)-C(2)*(s2*aHa)+s*(dj[X]*sHG)+X_*s2HG; };
  { T Lu=s*g1[0]-C(4)*g[0], Lv=s*g1[1]+C(4)*g[1];
    T r=C(8)*(G*(XX*X_))+XX*((s*dv[X]+C(2)*X_)*(Lu*g[1])+(s*du[X]-C(2)*X_)*(Lv*g[0]));
    r=r-C(4)*(s2*(g1[0]*g[1]))*(dv[X]*XX)-C(6)*((s2*G)*(du[X]*dv[X]*X_))-C(8)*((s*G)*(dv[X]*XX))-XX*(s*(g1[0]*X_+g[0]*du[X]))*Lv;
    res[k++]=r+TR(0,1)-C(6)*(s2*Q[2]); }
  T PU[2],PS[2];
  for(int i=0;i<2;i++){ const T gi=g[i],gb=g[1-i],gp=g1[i],gpp=g2[i],Xi=I.d[i][X],Xii=I.dd[i][X]; const T e2=C(i==0?2:-2),e4=C(i==0?4:-4),e8=C(i==0?8:-8);
    const T X3=XX*X_, L=s*gp-e4*gi, cX=s*Xi-e2*X_;
    const T ga=gb*X3*(C(2)*(s2*(gpp*gi-gp*gp))+C(8)*(gi*gi));      // 4 g (ln tau)_ii
    const T gb_=gb*X3*(s2*(gp*gp)-e4*(s*(gi*gp)));                 // 2 g' (ln tau)_i
    const T gT=gi*TR(i,i)-C(4)*((G*s2)*(gp*(Xi*XX)))-C(6)*((gi*G*s2)*(Xi*Xi*X_))-e8*((s*(gi*G))*(Xi*XX))-gb*XX*(s*(gp*X_+gi*Xi))*L;
    PU[i]=ga+gb_-C(2)*((G*XX)*(cX*L))-gT+C(6)*((gi*s2)*Q[i]);
    PS[i]=ga+C(4)*((gi*G)*(s2*((X_*Xii-Xi*Xi)*X_)+C(2)*X3))+gb_+C(2)*((gp*s)*(G*(XX*cX)))-gT+C(2)*((gi*s2)*Q[i]); }
  res[k++]=PU[0]+PU[1];
  res[k++]=PS[0]-PS[1];
  if(k!=NRES){puts("internal");exit(4);}
}

// ---------------------------------------------------------------- data
struct Term{ int e[7]; i128 c; };
static std::vector<Term> POLY[NPOLY];
static i128 parse(const char*s){ bool n=*s=='-'; if(n)s++; i128 r=0; for(;*s;s++){ if(*s<'0'||*s>'9'){puts("parse");exit(5);} r=r*10+(*s-'0'); } return n?-r:r; }
static void load(const char*fn,bool raw){ FILE*fp=fopen(fn,"r"); if(!fp){perror(fn);exit(5);} char buf[256],nm[64],num[128];
  if(!fgets(buf,256,fp))exit(5); int left=0,cur=-1;
  while(fgets(buf,256,fp)){ if(left==0){ int n; if(sscanf(buf,"%63s %d",nm,&n)<2)continue; left=n; cur=-1; for(int i=0;i<NPOLY;i++) if(!strcmp(nm,PN[i])&&((i<=NTT)==raw)) cur=i; if(cur>=0&&POLY[cur].size()){puts("dup");exit(5);} continue; }
    left--; if(cur<0)continue; Term t; if(sscanf(buf,"%d %d %d %d %d %d %d %127s",t.e,t.e+1,t.e+2,t.e+3,t.e+4,t.e+5,t.e+6,num)!=8){puts("fmt");exit(5);} t.c=parse(num); POLY[cur].push_back(t); }
  fclose(fp); }

static int DG[7]; static u128 HMAX;
static std::string dec(u128 x){ std::string s; do{ s.insert(s.begin(),char('0'+(int)(x%10))); x/=10;}while(x); return s; }
static void bounds(bool pr){
  In<Deg> D; In<Ht> H; Deg*dv[5]={&D.u,&D.v,&D.w,&D.m,&D.b}; int ix[5]={0,1,2,3,6};
  for(int i=0;i<5;i++){ dv[i]->z=false; dv[i]->d[ix[i]]=1; } H.u=H.v=H.w=H.m=H.b=Ht::c(1);
  for(int p=0;p<NPOLY;p++) for(int o=0;o<5;o++){                 // o: f, d_u, d_v, d_uu, d_vv
    Deg d; u128 h=0;
    for(auto&t:POLY[p]){ int e[7]; memcpy(e,t.e,sizeof e); i128 c=t.c<0?-t.c:t.c; int var=(o==1||o==3)?0:1, n=o==0?0:(o<3?1:2);
      for(int j=0;j<n;j++){ c*=e[var]; e[var]--; } if(c==0)continue; h+=(u128)c; d.z=false; for(int i=0;i<7;i++) if(e[i]>d.d[i]) d.d[i]=e[i]; }
    Ht hh; hh.h=h;
    if(o==0){D.f[p]=d;H.f[p]=hh;} else if(o<3){D.d[o-1][p]=d;H.d[o-1][p]=hh;} else {D.dd[o-3][p]=d;H.dd[o-3][p]=hh;} }
  Deg rd[NRES]; Ht rh[NRES]; residuals<Deg>(D,1,rd); residuals<Ht>(H,1,rh);
  memset(DG,0,sizeof DG); HMAX=0;
  for(int r=0;r<NRES;r++){ if(pr){ printf("%-10s deg(u,v,w,m,q,c,b) <= (",RN[r]); for(int i=0;i<7;i++)printf("%d%s",rd[r].d[i],i<6?",":")"); printf("   L1 norm <= %.3e\n",(double)rh[r].h); }
    for(int i=0;i<7;i++) if(rd[r].d[i]>DG[i]) DG[i]=rd[r].d[i]; if(rh[r].h>HMAX) HMAX=rh[r].h; }
}
static u64 mulmod(u64 a,u64 b,u64 n){return (u128)a*b%n;}
static bool isprime(u64 n){ static const u64 B[12]={2,3,5,7,11,13,17,19,23,29,31,37}; for(u64 q:B) if(n%q==0) return n==q; u64 d=n-1; int s=0; while(!(d&1)){d>>=1;s++;}
  for(u64 a:B){ u64 x=1,y=a,e=d; while(e){ if(e&1)x=mulmod(x,y,n); y=mulmod(y,y,n); e>>=1;} if(x==1||x==n-1)continue; bool ok=false; for(int i=1;i<s;i++){x=mulmod(x,x,n); if(x==n-1){ok=true;break;}} if(!ok)return false;} return true; }
static void setprime(u64 p){ P=p; if(p>>61){puts("p too big");exit(6);} u64 inv=1; for(int i=0;i<6;i++) inv*=2-p*inv; NI=-inv; u128 r=((u128)1<<64)%p; R2=(u64)(r*r%p); for(int k=-32;k<32;k++) SMALL[k+32]=toM(k); }
static u64 primeno(int i){ u64 n=((u64)1<<61)-1000000000001ull*(i+1); if(!(n&1))n--; while(!isprime(n))n-=2; return n; }

static const int MU=7,MB=7,MC=3,MQ=5,MW=11,MM=10;          // array sizes: exponents < these
#ifndef NO_MAIN
int main(int argc,char**argv){
  if(argc<2){puts("usage");return 2;}
  std::string mode=argv[1];
  const char*src=getenv("RING_POLYS")?getenv("RING_POLYS"):"data/polys2.txt", *der=getenv("RING_DERIVED")?getenv("RING_DERIVED"):"data/derived.txt";
  load(src,true); load(der,false);
  for(int p=0;p<NPOLY;p++){ if(POLY[p].empty()){printf("missing %s\n",PN[p]);return 5;} for(auto&t:POLY[p]) if(t.e[0]>=MU||t.e[1]>=MU||t.e[2]>=MW||t.e[3]>=MM||t.e[4]>=MQ||t.e[5]>=MC||t.e[6]>=MB){puts("size");return 5;} }
  bounds(mode=="bounds");
  u64 p0=primeno(0),p1=primeno(1); u128 pp=(u128)p0*p1;
  if(mode=="bounds"){ printf("max degrees"); double n=1; for(int i=0;i<7;i++){printf(" %d",DG[i]); n*=DG[i]+1;} printf("  grid points %.4g\nmax L1 norm %s\nprimes %llu %llu product %s  ratio %.3g  %s\n",n,dec(HMAX).c_str(),(unsigned long long)p0,(unsigned long long)p1,dec(pp).c_str(),(double)pp/(double)HMAX,pp>HMAX?"OK: product > norm":"NOT ENOUGH"); return pp>HMAX?0:1; }
  if(argc<5)return 2;
  setprime(primeno(atoi(argv[2]))); int w0=atoi(argv[3]),w1=atoi(argv[4]); int sigma=argc>5?atoi(argv[5]):1;
  if(argc>7){ int a=atoi(argv[6]),t=atoi(argv[7]); POLY[a][t].c+=1; printf("control: 1 added to coefficient no. %d of %s\n",t,PN[a]); }
  auto T0=std::chrono::steady_clock::now();
  int nn[7]; for(int i=0;i<7;i++) nn[i]=DG[i]+1;
  if(w1>nn[2]) w1=nn[2];
  auto node=[&](int i,int j){ return j-nn[i]/2; };           // nn[i] consecutive integers, distinct mod P
  auto pw=[&](int i,int j,int e){ Mod r=Mod::c(1),b=toM(node(i,j)); while(e--) r=r*b; return r; };
  // tables of z^k, k z^(k-1), k(k-1) z^(k-2) for u and v
  std::vector<Mod> tab[2]; for(int i=0;i<2;i++){ tab[i].resize(nn[i]*3*MU); for(int j=0;j<nn[i];j++) for(int o=0;o<3;o++) for(int k=0;k<MU;k++){ long c=o==0?1:(o==1?k:k*(k-1)); tab[i][(j*3+o)*MU+k]= c? toM(c)*pw(i,j,k-o):Mod{0}; } }
  const int S5=MQ*MC*MB*MU*MU,S4=MC*MB*MU*MU,S3=MB*MU*MU,S2=MU*MU;
  struct CT{int idx,wm; Mod c;}; std::vector<CT> ct[NPOLY]; int du[NPOLY],dvv[NPOLY];
  for(int p=0;p<NPOLY;p++){ du[p]=dvv[p]=0; for(auto&t:POLY[p]){ ct[p].push_back({(((t.e[4]*MC+t.e[5])*MB+t.e[6])*MU+t.e[0])*MU+t.e[1],t.e[2]*MM+t.e[3],toM(t.c)}); if(t.e[0]>du[p])du[p]=t.e[0]; if(t.e[1]>dvv[p])dvv[p]=t.e[1]; } }
  std::vector<Mod> A5_(NPOLY*S5),A4_(NPOLY*S4),A3_(NPOLY*S3),A2_(NPOLY*S2); std::vector<Mod> RU(NPOLY*3*MU);
  std::vector<unsigned long long> bad(NRES,0); unsigned long long pts=0;
  In<Mod> I; Mod res[NRES];
  auto collapse=[&](const Mod*in,Mod*out,int n,int M,const Mod*pwr){ for(int i=0;i<n;i++){ u128 t=0; for(int k=0;k<M;k++) t+=(u128)in[k*n+i].x*pwr[k].x; out[i]=Mod{redc(t)}; } };  // at most 7 products < P^2 each: 7P^2 < P 2^64
  for(int iw=w0;iw<w1;iw++){ I.w=toM(node(2,iw)); Mod pW[MW]; for(int k=0;k<MW;k++)pW[k]=pw(2,iw,k);
   for(int im=0;im<nn[3];im++){ I.m=toM(node(3,im)); Mod wm[MW*MM]; for(int k=0;k<MW;k++) for(int l=0;l<MM;l++) wm[k*MM+l]=pW[k]*pw(3,im,l);
    std::fill(A5_.begin(),A5_.end(),Mod{0});
    for(int p=0;p<NPOLY;p++){ Mod*a=&A5_[p*S5]; for(auto&t:ct[p]) a[t.idx]=a[t.idx]+t.c*wm[t.wm]; }
    for(int iq=0;iq<nn[4];iq++){ Mod pq[MQ]; for(int k=0;k<MQ;k++)pq[k]=pw(4,iq,k);
     for(int p=0;p<NPOLY;p++) collapse(&A5_[p*S5],&A4_[p*S4],S4,MQ,pq);
     for(int ic=0;ic<nn[5];ic++){ Mod pc[MC]; for(int k=0;k<MC;k++)pc[k]=pw(5,ic,k);
      for(int p=0;p<NPOLY;p++) collapse(&A4_[p*S4],&A3_[p*S3],S3,MC,pc);
      for(int ib=0;ib<nn[6];ib++){ I.b=toM(node(6,ib)); Mod pb[MB]; for(int k=0;k<MB;k++)pb[k]=pw(6,ib,k);
       for(int p=0;p<NPOLY;p++) collapse(&A3_[p*S3],&A2_[p*S2],S2,MB,pb);
       for(int iu=0;iu<nn[0];iu++){ I.u=toM(node(0,iu));
        for(int p=0;p<NPOLY;p++) for(int o=0;o<3;o++){ const Mod*tu=&tab[0][(iu*3+o)*MU]; for(int j=0;j<=dvv[p];j++){ u128 t=0; for(int k=0;k<=du[p];k++) t+=(u128)A2_[p*S2+k*MU+j].x*tu[k].x; RU[(p*3+o)*MU+j]=Mod{redc(t)}; } }
        for(int iv=0;iv<nn[1];iv++){ I.v=toM(node(1,iv)); const Mod*tv=&tab[1][iv*3*MU];
         for(int p=0;p<NPOLY;p++){ const Mod*r=&RU[p*3*MU]; int J=dvv[p]; u128 a=0,b=0,c=0,d=0,e=0;
           for(int j=0;j<=J;j++){ a+=(u128)r[j].x*tv[j].x; b+=(u128)r[MU+j].x*tv[j].x; c+=(u128)r[2*MU+j].x*tv[j].x; d+=(u128)r[j].x*tv[MU+j].x; e+=(u128)r[j].x*tv[2*MU+j].x; }
           I.f[p]=Mod{redc(a)}; I.d[0][p]=Mod{redc(b)}; I.dd[0][p]=Mod{redc(c)}; I.d[1][p]=Mod{redc(d)}; I.dd[1][p]=Mod{redc(e)}; }
         residuals<Mod>(I,sigma,res); pts++;
         for(int r=0;r<NRES;r++) bad[r]+= res[r].x!=0;
        } } } } } }
   double el=std::chrono::duration<double>(std::chrono::steady_clock::now()-T0).count(); unsigned long long tb=0; for(auto x:bad)tb+=x;
   printf("prime %llu  w-node %d (w=%d) done, points %llu, nonzero residuals %llu, %.0f s\n",(unsigned long long)P,iw,node(2,iw),pts,tb,el); fflush(stdout);
   if(mode=="bad") break; }
  unsigned long long tb=0; for(int r=0;r<NRES;r++){ tb+=bad[r]; if(bad[r]) printf("  REJECTED %-10s nonzero at %llu of %llu points\n",RN[r],bad[r],pts); }
  printf("RESULT prime %llu w-nodes [%d,%d) of %d, m-nodes %d, sigma %d: %s\n",(unsigned long long)P,w0,w1,nn[2],nn[3],sigma,tb?"FAIL":"PASS: all 27 residuals vanish at every node");
  return tb?1:0;
}
#endif
