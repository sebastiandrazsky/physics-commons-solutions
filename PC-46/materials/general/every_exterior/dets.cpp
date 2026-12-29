// Interval arithmetic (double, every operation rounded outward by one unit in the last place; sin, cos, exp, log
// of libm are widened by 4 units). Verifies Lemma 3.1 and, with the argument cells, Section 4 (x_0) and Lemma 5.6 of every_exterior.md.
// c++ -O2 -ffp-contract=off -o dets dets.cpp && ./dets 8 60000 ; ./dets cells
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <algorithm>
using namespace std;
static inline double dn(double x){return nextafter(x,-INFINITY);} static inline double up(double x){return nextafter(x,INFINITY);}
struct I{double a,b; I(double x=0):a(x),b(x){} I(double x,double y):a(x),b(y){}};
I operator+(I x,I y){return I(dn(x.a+y.a),up(x.b+y.b));} I operator-(I x,I y){return I(dn(x.a-y.b),up(x.b-y.a));}
I operator*(I x,I y){double p=x.a*y.a,q=x.a*y.b,r=x.b*y.a,s=x.b*y.b;return I(dn(min(min(p,q),min(r,s))),up(max(max(p,q),max(r,s))));}
I operator/(I x,I y){if(y.a<=0&&y.b>=0){puts("division by 0");exit(1);}double p=x.a/y.a,q=x.a/y.b,r=x.b/y.a,s=x.b/y.b;return I(dn(min(min(p,q),min(r,s))),up(max(max(p,q),max(r,s))));}
double mag(I x){return max(fabs(x.a),fabs(x.b));} I sq(I x){double m=mag(x),l=(x.a<=0&&x.b>=0)?0:min(fabs(x.a),fabs(x.b));return I(max(0.,dn(l*l)),up(m*m));}
I trig(I x,bool s){double m=.5*(x.a+x.b),r=up(max(x.b-m,m-x.a));double v=s?sin(m):cos(m);r=up(r+1e-15);return I(max(-1.,dn(v-r)),min(1.,up(v+r)));}
I Sin(I x){return trig(x,true);} I Cos(I x){return trig(x,false);}
double wid(double v){return fabs(v)*1e-15+1e-300;}
I Exp(I x){double u=exp(x.a),v=exp(x.b);return I(max(0.,u-wid(u)),v+wid(v));} I Sqrt(I x){return I(max(0.,dn(sqrt(x.a))),up(sqrt(x.b)));}
I Erf(I x){double u=erf(x.a),v=erf(x.b);return I(u-1e-14,min(1.,v+1e-14));}
I ipow(I x,int n){I r(1);while(n){if(n&1)r=r*x;x=(n>1)?sq(x):x;n>>=1;}return r;}
double upow(double x,int n){I r=ipow(I(x),n);return r.b;}
const I PI(3.141592653589793,3.1415926535897936);
I lam,J1; int sgn; I Ms;
I f2(I x){return (I(3)-sq(x))*Sin(x)-I(3)*x*Cos(x);}            // x^3 j_2(x)
I M0(I r){I x=lam*r;return ipow(r,4)-(r*Sin(x)/sq(lam)-sq(r)*Cos(x)/lam)/J1;}
I M1(I r){I x=lam*r;return I(4)*ipow(r,3)-(Sin(x)/sq(lam)-r*Cos(x)/lam+sq(r)*Sin(x))/J1;}
I M2(I r){I x=lam*r;return I(12)*sq(r)-(I(3)*r*Sin(x)+lam*sq(r)*Cos(x))/J1;}
I bis(I(*f)(I),double l,double h){I fl=f(I(l)),fh=f(I(h));bool neg=fl.b<0;if(!((neg&&fh.a>0)||(fl.a>0&&fh.b<0))){puts("no sign change");exit(1);}
  for(int i=0;i<200;i++){double m=.5*(l+h);if(m<=l||m>=h)break;I v=f(I(m));if(v.a<=0&&v.b>=0)break;if((v.b<0)==neg)l=m;else h=m;}
  // shrink from both sides around the undecided middle
  double m=.5*(l+h);double a=l,b=h;for(int i=0;i<60;i++){double c=.5*(a+m);I v=f(I(c));if(!(v.a<=0&&v.b>=0)&&((v.b<0)==neg))a=c;else break;}
  for(int i=0;i<60;i++){double c=.5*(b+m);I v=f(I(c));if(!(v.a<=0&&v.b>=0)&&((v.b<0)!=neg))b=c;else break;}return I(a,b);}
I ghat(I r,int m){I t=I(0)-sq(lam*r)/I(4),term(1),s(1);for(int k=1;k<400;k++){I q=t/(I(k)*(I(2.*m+.5)+I(k-1)));term=term*q;s=s+term;if(mag(q)<.5&&mag(term)<1e-18)break;}
  return s+I(-1e-17,1e-17);}
// ---- two cells (Section 4): sign change of the angular momentum and phi_l(1)!=0 for l=1,3,5,7 ----
I G2(I r){return M0(r)/ipow(r,4);}
void bes(int l,I x,I&j,I&jp,I&y,I&yp){I a=Sin(x)/x,b=(Sin(x)/x-Cos(x))/x,p=I(0)-Cos(x)/x,q=(I(0)-Cos(x)/x-Sin(x))/x;
  for(int k=1;k<l;k++){I t=I(2*k+1)/x*b-a;a=b;b=t;t=I(2*k+1)/x*q-p;p=q;q=t;}
  j=b;y=q;jp=a-I(l+1)/x*b;yp=p-I(l+1)/x*q;}
int cells(){lam=bis(f2,9.0,9.2);J1=(Sin(lam)/lam-Cos(lam))/lam;I r1=bis(G2,.4,.6),j,jp,y,yp,j2z,d;
  bes(2,lam*r1,j2z,jp,y,yp);d=lam*j2z/(r1*J1);I X;
  auto S=[&](I x){I li=x/r1,a,b,c,e,f;bes(1,x,a,c,e,f);bes(2,x,b,c,e,f);I C=d*a/(li*b);
    return C*li*ipow(r1,5)/I(5)-ipow(r1,4)*d/li+lam*(I(1)-ipow(r1,5))/I(5)+ipow(r1,4)*d/lam;};
  double l=4.6,h=5.75;I sl=S(I(l)),sh=S(I(h));printf("S(4.6) in [%g,%g], S(5.75) in [%g,%g]\n",sl.a,sl.b,sh.a,sh.b);
  for(int i=0;i<60;i++){double m=.5*(l+h);I v=S(I(m));if(v.a<=0&&v.b>=0)break;if((v.b<0)==(sl.b<0))l=m;else h=m;}
  l-=1e-9;h+=1e-9;I a=S(I(l)),b=S(I(h));X=I(l,h);printf("r_1 in [%.12f,%.12f], x_0 in [%.10f,%.10f], opposite signs at the ends: %s\n",r1.a,r1.b,l,h,(a.b<0&&b.a>0)||(a.a>0&&b.b<0)?"yes":"NO");
  I li=X/r1,a1,a2;bes(1,X,a1,jp,y,yp);bes(2,X,a2,jp,y,yp);I C=d*a1/(li*a2),beta=sq(lam)-C*sq(li);
  for(int n=1;n<=7;n+=2){bes(n,X,j,jp,y,yp);I u=j/r1,up_=(li*jp-j/r1)/r1+beta/d*u,g=r1*u,gp=u+r1*up_,z=lam*r1,k,kp;
    bes(n,z,j,jp,y,yp);I p=(g*yp-gp/lam*y)*sq(z),s=(gp/lam*j-g*jp)*sq(z);bes(n,lam,j,jp,y,yp);I f=p*j+s*y;double w=1;for(int i=1;i<=n;i++)w*=li.a/(2*i+1);
    printf("l=%d: phi_l(1) (normalised) in [%.6f,%.6f] %s\n",n,f.a/w,f.b/w,(f.a>0||f.b<0)?"nonzero":"UNDECIDED");}
  return 0;}
int main(int c,char**v){if(c>1&&v[1][0]=='c')return cells();int nmax=c>1?atoi(v[1]):8;const int N=c>2?atoi(v[2]):60000;
 for(int n=1;n<=nmax;n++){
  // zero of j_2 number n: x^3 j_2 changes sign; bracket ((n+1)pi-3/((n+1)pi)-+0.25)
  double g0=(n+1)*M_PI-3/((n+1)*M_PI);lam=I(0);lam=bis(f2,g0-.3,g0+.3);J1=(Sin(lam)/lam-Cos(lam))/lam;
  I kap=I(25)/I(7)-I(50)/sq(lam);
  vector<I> R(N),W(N),W1(N),W2(N),Rc(N);vector<double> aW(N);double best=0,rb=0;
  for(int i=0;i<N;i++){double x=(i+.5)/N;double y=mag(M0(I(x)));if(y>best){best=y;rb=x;}}
  sgn=M0(I(rb)).a>0?1:-1;I rs=bis(M1,rb-2./N,min(rb+2./N,1-1e-9));Ms=M0(rs);
  I hw=I(0,1)/I(N);hw=I(-up(.5/N),up(.5/N));
  for(int i=0;i<N;i++){I x=(I(i)+I(.5))/I(N);Rc[i]=x;R[i]=x+hw;W1[i]=M1(R[i])/Ms;W2[i]=M2(R[i])/Ms;W1[i]=M1(x)/Ms+W2[i]*hw;I w=M0(x)/Ms;W[i]=w;aW[i]=mag(w+W1[i]*hw);}
  // neighbourhood of r_*
  double bestm0=1e9,bh=0,beta=0,bcu=0,bcl=0;
  for(double fr=.10;fr<=.45;fr+=.05){double h=min(fr*2*M_PI/lam.a,.999*(1-rs.b));double cu=1e300,cl=0,eta=0;bool ok=true;double G1=0;
   for(int i=0;i<N;i++){bool out=R[i].b<rs.a-h||R[i].a>rs.b+h;bool in=R[i].a>=rs.b-h&&R[i].b<=rs.a+h;
    if(!in)eta=max(eta,aW[i]);
    if(!out){I w=W[i]+W1[i]*hw;if(w.a<=0){ok=false;break;}I p=(sq(W1[i])-w*W2[i])/sq(w);cu=min(cu,p.a/2);cl=max(cl,p.b/2);
     I r4=ipow(R[i],4);G1=max(G1,mag(W1[i]/r4-I(4)*w/(r4*R[i])));}}
   if(!ok||cu<=0||eta>=1)continue;cu*=1-1e-12;cl*=1+1e-12;h=h*(1-1e-9);
   auto good=[&](int m){int k=m-1;if(k<2/log(1/eta)+1)return false;double ek=upow(eta,k),em=upow(eta,m);
     I Il=Sqrt(PI/(I(m)*I(cl)))*Erf(I(h)*Sqrt(I(m)*I(cl)));double rm=(I(rs.a)-I(h)).a;I rp=I(rs.b)+I(h);
     I Jl=ipow(I(rm),4)*Sqrt(PI/(I(k)*I(cl)))*Erf(I(h)*Sqrt(I(k)*I(cl)));
     I II=Il-I(em),JJ=Jl-I(ek);if(II.a<=0||JJ.a<=0)return false;
     I V=ipow(rp,4)*Sqrt(PI)/I(2)/(I(k)*I(cu)*Sqrt(I(k)*I(cu)));
     I D=sq(lam)/I(4)*(I(G1)*V/II/(I(1)-I(ek)/Jl)+I(ek)*I(2)/(II*JJ));
     I q=I(em)/Il;I lo=(I(1)-sq(lam)*sq(rp)/(I(2)*I(4*m+1))-q)/(I(1)+q);return (lo-D).a>0;};
   int m0=2;while(m0<100000&&!good(m0))m0++;   // all bounds in good() improve with m
   if(m0<bestm0){bestm0=m0;bh=h;beta=eta;bcu=cu;bcl=cl;}}
  if(bestm0>5e4){printf("n=%d: no tail bound\n",n);continue;}
  int m0=(int)bestm0;double worst=1e300;int wm=0;bool fail=false;
  for(int m=2;m<m0;m++){I A(0),B(0),IJ_I(0),IJ_J(0);I H=I(1)/I(N);double c24=up(1./(24.*N)/N/N);
   double la2=up(lam.b*lam.b),gd2=la2/(4*m+1)*(1+1e-14);double e1=0,e2=0,e3=0,e4=0;
   for(int i=0;i<N;i++){I Wm1=ipow(W[i],m-1),Wm=Wm1*W[i],r4=ipow(Rc[i],4),g=ghat(Rc[i],m);
     IJ_I=IJ_I+Wm;IJ_J=IJ_J+Wm1*r4;A=A+Wm*g;B=B+Wm1*r4*g;
     double w=aW[i],w1=mag(W1[i]),w2=mag(W2[i]),r=R[i].b;
     auto sec=[&](int p,double f,double f1,double f2){double wp1=upow(w,p-1),wp2=p>=2?upow(w,p-2):0;return p*(p-1.)*wp2*w1*w1*f+p*wp1*w2*f+2*p*wp1*w1*f1+wp1*w*f2;};
     double r3=r*r*r,q4=r3*r,g1=gd2*r;
     e1+=sec(m,1,0,0);e2+=sec(m-1,q4,4*r3,12*r*r);e3+=sec(m,1,g1,gd2);e4+=sec(m-1,q4,4*r3+q4*g1,12*r*r+8*r3*g1+q4*gd2);}
   auto pm=[&](double e){double z=e*c24*(1+1e-9);return I(-z,z);};
   I i_=IJ_I*H+pm(e1),j_=IJ_J*H+pm(e2),a_=A*H+pm(e3),b_=B*H+pm(e4);
   I D=I(m+1)*a_*j_-I(m)*i_*b_;I q=D/(i_*j_);if(!(q.a>0||q.b<0)){fail=true;printf("  m=%d undecided [%g,%g]\n",m,q.a,q.b);}
   double z=q.a>0?q.a:-q.b;if(z<worst){worst=z;wm=m;}if(m<=3)printf("  n=%d m=%d D/(IJ) in [%.5f,%.5f], I=%.5f J=%.5f\n",n,m,q.a,q.b,i_.a,j_.a);}
  printf("n=%d lambda=[%.12f,%.12f] kappa_n>=%.6f r_*=%.6f M_*=%.5f max|M/M_*| outside |r-r_*|<%.4f: %.4f; tail bound from m=%d; 2<=m<m0: %s, smallest |D_m|/(I_m J_m)>=%.4f at m=%d\n",n,lam.a,lam.b,kap.a,rs.a,Ms.a,bh,beta,m0,fail?"FAILED":"all D_m != 0",worst,wm);fflush(stdout);}
}
