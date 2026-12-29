// Cross-check of the reduction used in certify.cpp against the unreduced 5D tensors.
// Metric and gauge field are built from polys2.txt only, as 2-jets in (u,v) modulo a prime; Christoffel symbols, Ricci tensor and
// Maxwell-Chern-Simons vector are computed in the coordinates (t,phi,psi,u,v) from their definitions, all components.
// Test 1: constant parameters (random; m=0; m=-1/5): all 15+5 components must vanish.
// Test 2: q,c,b replaced by arbitrary functions of (u,v) (random 2-jets). The algebraic relations A1-A5 survive, the field equations do not;
//         the reduced residuals of certify.cpp must equal the brute-force tensors times the clearing factors, with non-zero values.
#define NO_MAIN
#include "certify.cpp"
#include <random>
#include <algorithm>
struct J{ Mod a[6]; };                     // f, u, v, uu, uv, vv
static Mod Z0{0};
static J jc(Mod x){ J r; r.a[0]=x; for(int i=1;i<6;i++) r.a[i]=Z0; return r; }
static J operator+(const J&x,const J&y){ J r; for(int i=0;i<6;i++) r.a[i]=x.a[i]+y.a[i]; return r; }
static J operator-(const J&x,const J&y){ J r; for(int i=0;i<6;i++) r.a[i]=x.a[i]-y.a[i]; return r; }
static J operator*(const J&x,const J&y){ J r; const Mod*p=x.a,*q=y.a; r.a[0]=p[0]*q[0]; r.a[1]=p[1]*q[0]+p[0]*q[1]; r.a[2]=p[2]*q[0]+p[0]*q[2];
  Mod t=p[1]*q[1]; r.a[3]=p[3]*q[0]+t+t+p[0]*q[3]; t=p[2]*q[2]; r.a[5]=p[5]*q[0]+t+t+p[0]*q[5]; r.a[4]=p[4]*q[0]+p[1]*q[2]+p[2]*q[1]+p[0]*q[4]; return r; }
static Mod minv(Mod x){ if(x.x==0){puts("division by 0");exit(7);} u64 e=P-2; Mod r=Mod::c(1); while(e){ if(e&1)r=r*x; x=x*x; e>>=1;} return r; }
static J jinv(const J&x){ Mod i=minv(x.a[0]); J y=jc(i); const J two=jc(Mod::c(2)); y=y*(two-x*y); y=y*(two-x*y); return y; }
static J dj(const J&x,int M){ J r=jc(Z0); if(M==3){r.a[0]=x.a[1];r.a[1]=x.a[3];r.a[2]=x.a[4];} if(M==4){r.a[0]=x.a[2];r.a[1]=x.a[4];r.a[2]=x.a[5];} return r; }
static std::mt19937_64 rng(20261228);
static Mod rnd(){ return Mod{rng()%P}; }
static J var(Mod x,int k){ J r=jc(x); if(k) r.a[k]=Mod::c(1); return r; }
static J poly(int p,const J*x){ static J pw[7][12]; for(int i=0;i<7;i++){ pw[i][0]=jc(Mod::c(1)); for(int k=1;k<12;k++) pw[i][k]=pw[i][k-1]*x[i]; }
  J r=jc(Z0); for(auto&t:POLY[p]){ J y=jc(toM(t.c)); for(int i=0;i<7;i++) if(t.e[i]) y=y*pw[i][t.e[i]]; r=r+y; } return r; }
int main(){
  load("data/polys2.txt",true); load("data/derived.txt",false); setprime(primeno(3));
  const Mod half=minv(Mod::c(2)), third=minv(Mod::c(3)); int fails=0;
  for(int tc=0;tc<9;tc++){
    bool gen=tc>=5; J x[7]; x[0]=var(rnd(),1); x[1]=var(rnd(),2); for(int i=2;i<7;i++) x[i]=jc(rnd());
    const char*what="random constants"; if(tc==3){x[3]=jc(Z0);what="m=0";} if(tc==4){x[3]=jc(Z0-minv(Mod::c(5)));what="m=-1/5";}
    if(gen){ what="q,c,b arbitrary functions"; for(int i=4;i<7;i++) for(int k=0;k<6;k++) x[i].a[k]=rnd(); }
    J F_[NPOLY]; for(int p=0;p<NPOLY;p++) F_[p]=poly(p,x);
    const J one=jc(Mod::c(1)),two=jc(Mod::c(2)); J s=x[0]-x[1],s2=s*s,w=x[2],m=x[3],D=one-x[6]*x[6];
    auto gg=[&](J z){ return (z*z+(w-two)*z+one)*(m*m*z*z-(one+m*m-m*m*w)*z+one); };
    J gu=gg(x[0]),gv=gg(x[1]),iGX=jinv(gu*gv*F_[X]),iX=jinv(F_[X]);
    J gi[5][5],gl[5][5]; for(auto&r:gi)for(auto&y:r)y=jc(Z0); for(auto&r:gl)for(auto&y:r)y=jc(Z0);
    int NN[3][3]={{NTT,NTP,NTS},{NTP,NPP,NPS},{NTS,NPS,NSS}};
    for(int i=0;i<3;i++)for(int j=0;j<3;j++) gi[i][j]=(i+j==0?F_[NTT]:s2*F_[NN[i][j]])*iGX;
    auto cof=[&](int i,int j){ int a=(i+1)%3,b=(i+2)%3,c=(j+1)%3,d=(j+2)%3; return gi[a][c]*gi[b][d]-gi[a][d]*gi[b][c]; };
    J det=gi[0][0]*cof(0,0)+gi[0][1]*cof(0,1)+gi[0][2]*cof(0,2),idet=jinv(det);
    for(int i=0;i<3;i++)for(int j=0;j<3;j++) gl[i][j]=cof(i,j)*idet;
    J kap=(m-one)*w*w, chi=F_[X]*jinv(kap*s2);                        // rescaled conformal factor, regular at m=0
    gl[3][3]=jc(Z0)-chi*jinv(gu); gl[4][4]=chi*jinv(gv); gi[3][3]=jinv(gl[3][3]); gi[4][4]=jinv(gl[4][4]);
    J sq=chi*jinv(s2);                                                 // sqrt(-g)
    { J t=det*gi[3][3]*gi[4][4]*sq*sq+one; for(int k=0;k<6;k++) if(t.a[k].x){puts("sqrt(-g) wrong");fails++;break;} }
    J A[5]; A[0]= gen? F_[AL]*iX : F_[AT0]*iX*jinv(D); A[1]=F_[AP]*iX; A[2]=F_[AS]*iX; A[3]=A[4]=jc(Z0);
    J Gam[5][5][5];
    for(int p=0;p<5;p++)for(int a=0;a<5;a++)for(int b=0;b<5;b++){ J t=jc(Z0); for(int q=0;q<5;q++) t=t+gi[p][q]*(dj(gl[q][b],a)+dj(gl[q][a],b)-dj(gl[a][b],q)); Gam[p][a][b]=t*jc(half); }
    J F[5][5],Fu[5][5]; for(int a=0;a<5;a++)for(int b=0;b<5;b++) F[a][b]=dj(A[b],a)-dj(A[a],b);
    for(int a=0;a<5;a++)for(int b=0;b<5;b++){ J t=jc(Z0); for(int c=0;c<5;c++)for(int d=0;d<5;d++) t=t+gi[a][c]*gi[b][d]*F[c][d]; Fu[a][b]=t; }
    Mod F2=Z0; for(int a=0;a<5;a++)for(int b=0;b<5;b++) F2=F2+(F[a][b]*Fu[a][b]).a[0];
    Mod E[5][5],M5[5];
    for(int a=0;a<5;a++)for(int b=0;b<5;b++){ Mod r=Z0; for(int p=0;p<5;p++){ r=r+dj(Gam[p][a][b],p).a[0]-dj(Gam[p][p][a],b).a[0]; for(int q=0;q<5;q++) r=r+(Gam[p][p][q]*Gam[q][a][b]-Gam[p][b][q]*Gam[q][p][a]).a[0]; }
      Mod ff=Z0; for(int c=0;c<5;c++)for(int d=0;d<5;d++) ff=ff+(F[a][c]*F[b][d]*gi[c][d]).a[0];
      E[a][b]=r-Mod::c(3)*half*(ff-half*third*gl[a][b].a[0]*F2); }               // R_ab-(3/2)(F_ac F_b^c - g_ab F^2/6)
    int pm[5]={0,1,2,3,4}; for(auto&y:M5)y=Z0;
    for(int n=0;n<5;n++) for(int a=0;a<5;a++) M5[n]=M5[n]+dj(sq*Fu[a][n],a).a[0];
    do{ int inv=0; for(int i=0;i<5;i++)for(int j=i+1;j<5;j++) inv+=pm[i]>pm[j]; Mod t=half*half*F[pm[1]][pm[2]].a[0]*F[pm[3]][pm[4]].a[0]; M5[pm[0]]= inv&1? M5[pm[0]]-t : M5[pm[0]]+t; }while(std::next_permutation(pm,pm+5));
    int nz=0; for(auto&r:E)for(auto&y:r)nz+=y.x!=0; int nm=0; for(auto&y:M5)nm+=y.x!=0;
    // reduced residuals
    In<Mod> I; I.u=x[0].a[0];I.v=x[1].a[0];I.w=w.a[0];I.m=m.a[0];I.b=x[6].a[0];
    for(int p=0;p<NPOLY;p++){ I.f[p]=F_[p].a[0];I.d[0][p]=F_[p].a[1];I.d[1][p]=F_[p].a[2];I.dd[0][p]=F_[p].a[3];I.dd[1][p]=F_[p].a[5]; }
    Mod res[NRES]; residuals<Mod>(I,1,res); int alg=0,fz=0; for(int r=0;r<15;r++)alg+=res[r].x!=0; for(int r=15;r<NRES;r++)fz+=res[r].x!=0;
    // expected values from the brute-force tensors
    Mod GG=(gu*gv).a[0],X3=(F_[X]*F_[X]*F_[X]).a[0],S=s.a[0],S3=S*S*S,GX3=GG*X3,m2sq=Z0-Mod::c(2)*sq.a[0]; Mod ex[12]; int k=0;
    ex[k++]=GX3*S3*M5[0]; ex[k++]=GX3*M5[1]; ex[k++]=GX3*M5[2];
    for(int i=0;i<3;i++)for(int a=1;a<3;a++){ Mod t=Z0; for(int c=0;c<3;c++) t=t+E[i][c]*gi[c][a].a[0]; t=t*m2sq*GX3; if(i==a)t=t*S3*S; else if(i>0)t=t*S3; ex[k++]=t; }
    Mod cl=Mod::c(4)*S*S*GX3; ex[k++]=cl*E[3][4]; Mod hu=Z0-gu.a[0]*E[3][3],hv=gv.a[0]*E[4][4]; ex[k++]=cl*(hu-hv); ex[k++]=cl*(hu+hv);
    int eq=0; for(int r=0;r<12;r++) eq+=ex[r].x==res[15+r].x;
    bool ok= alg==0&&eq==12&&(gen? fz==12 : (nz==0&&nm==0&&fz==0)); if(!ok)fails++;
    printf("%-26s 5D Einstein nonzero %2d/25  Maxwell-CS nonzero %d/5  algebraic residuals nonzero %d/15  reduced field residuals nonzero %2d/12  equal to brute force %2d/12  %s\n",what,nz,nm,alg,fz,eq,ok?"ok":"PROBLEM");
  }
  printf("RESULT brute: %s\n",fails?"FAIL":"PASS"); return fails!=0;
}
