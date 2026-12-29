"""Checks for general.md. Needs mpmath, sympy, numpy. Run: python3 verify_general.py > general.out  (below 3 minutes).
EXACT = computer algebra or rational arithmetic. FLOAT = floating point without error bounds: evidence, not proof."""
import os,time,sys
os.environ.setdefault('OMP_NUM_THREADS','2');os.environ.setdefault('OPENBLAS_NUM_THREADS','2')
from math import factorial,pi,sqrt
from fractions import Fraction as Fr
import numpy as np, sympy as sp, mpmath as mp
np.seterr(all='ignore')
from numpy.polynomial import chebyshev as Ch, legendre as Le, polynomial as Po
T0=time.time(); BAD=[]
def say(*a): print(*a,flush=True)
def ok(name,c):
    say('   %-72s %s'%(name,'ok' if c else 'FAILED'));  BAD.extend([] if c else [name])
# ---------------------------------------------------------------- 1. constants and leading state
say('1. kappa_* and the leading state (40 digits, power series of the radial problem; no error bounds)')
mp.mp.dps=40
j2=lambda x:(3/x**3-1/x)*mp.sin(x)-3/x**2*mp.cos(x); j1=lambda x:mp.sin(x)/x**2-mp.cos(x)/x
lam=mp.findroot(j2,(mp.mpf('5.7'),mp.mpf('5.8')),solver='anderson'); kap=mp.mpf(25)/7-50/lam**2
say('   lambda = %s   kappa_* = 25/7-50/lambda^2 = %s'%(mp.nstr(lam,20),mp.nstr(kap,20)))
g=[];f=lam/3
for n in range(60): g.append((1 if n==0 else 0)-f/j1(lam)); f=-f*lam**2/((2*n+2)*(2*n+5))   # G=sum g_n rho^n
def X0sq(j,q,row11=None):
    A=5*j/(2*lam); p=[-8*lam**2*A*A*g[n]/((2*n+4)*(2*n+5)-6) for n in range(60)]
    c=q-sum(p); d=2*c+sum((2*n+4)*p[n] for n in range(60)); return 3*(q-(d+3*(q if row11 is None else row11))/3)
prs=[(mp.mpf(a),mp.mpf(b)) for a,b in (('.8','.73'),('1','1'),('1','-3'),('.3','.18'),('2','9'))]
ok('X_0^2 = 2(kappa_* j^2-q) for five pairs (j,q)',all(abs(X0sq(j,q)-2*(kap*j*j-q))<mp.mpf(10)**-30 for j,q in prs))
c=X0sq(prs[0][0],prs[0][1],prs[0][0]**2)-2*(kap*prs[0][0]**2-prs[0][1]); ok('control: Kerr value j^2 kept in row 11, disagreement %s'%mp.nstr(c,5),abs(c)>.1)
say('   Tomimatsu-Sato 2: condition (1.3) is |J|/M^2 > %s'%mp.nstr((4*kap-3)**-.5,15))
lam=float(lam);kap=float(kap);I4=1/7-2/lam**2
# ---------------------------------------------------------------- 2. Lemma 3.1
say('2. Lemma 3.1 (EXACT, all degrees n1,n2 <= 14)')
w=0;b1=True;eq=0
for a in range(1,15):
    for b in range(1,15):
        for l in range(a%2,a+1,2):
            for m in range(b%2,b+1,2):
                for q in range(abs(l-m),l+m+1,2):
                    B=2*a*b-(q*(q+1)-l*(l+1)-m*(m+1)); b1&=0<=B<=6*a*b; w=max(w,Fr(B,a*b))
ok('0 <= B_q <= 6 n1 n2; largest B_q/(n1 n2) = %s'%w,b1)
ok('(a): 2(N+1)/(N(N+1)-l(l+1)) <= 1 for l <= N-2',all(2*(N+1)<=N*(N+1)-l*(l+1) for N in range(2,60) for l in range(N%2,N-1,2)))
# ---------------------------------------------------------------- 3. exterior fields from axis data
D=16; K_,L_=np.meshgrid(np.arange(D+1),np.arange(D//2+1),indexing='ij'); deg=K_+2*L_; cut=deg<=D
def mul(a,b):
    c=np.zeros((D+1,D//2+1),complex)
    for k,l in zip(*np.nonzero(a)): c[k:,l:]+=a[k,l]*b[:D+1-k,:D//2+1-l]
    return c*cut
def dz(a): r=np.zeros_like(a);r[:-1]=(K_*a)[1:];return r
def dy(a): r=np.zeros_like(a);r[:,:-1]=(L_*a)[:,1:];return r
R2=np.zeros((D+1,D//2+1),complex);R2[2,0]=R2[0,1]=1;Yp=0*R2;Yp[0,1]=1
def solve_axis(m):
    """v(z^,varpi^^2) of (3.1) with v=sum m_n z^^n on the axis"""
    v=0*R2
    for it in range(12):
        vc=v.conj();Q=mul(v,v)+2*mul(v,deg*v)+mul(R2,mul(dz(v),dz(v))+4*mul(Yp,mul(dy(v),dy(v))))
        N=-2*mul(vc,Q);W=mul(R2,mul(v,vc));t=N;s=N.copy()
        for _ in range(8): t=mul(t,W);s=s+t
        n=0*R2;n[:len(m),0]=m
        for l in range(D//2): n[:,l+1]=(s[:,l]-dz(dz(n))[:,l])/(4*(l+1)**2)
        v=n*cut
    return v
def ev(c,z,y):
    zp=np.array([z**i for i in range(D+1)]);yp=np.array([y**i for i in range(D//2+1)]); return np.einsum('ab,a...,b...->...',c,zp,yp)
GX,GW=Le.leggauss(14);GX=(GX+1)/2;GW=GW/2
class Ext:
    """U, omega, k with derivatives by z and varpi, also at complex points; v^c = v with conjugated coefficients"""
    def __init__(s,m): s.v=solve_axis(np.array(m[:D+1],complex));s.c=[(s.v,dz(s.v),dy(s.v))];s.c.append(tuple(x.conj() for x in s.c[0]))
    def loc(s,z,w):
        R=np.sqrt(z*z+w*w);zh=z/R**2;wh=w/R**2;out=[]
        zz=1/R**2-2*z*z/R**4;zw=-2*z*w/R**4;ww=1/R**2-2*w*w/R**4
        for cv,cz,cy in s.c:
            v=ev(cv,zh,wh*wh);vz=ev(cz,zh,wh*wh);vw=2*wh*ev(cy,zh,wh*wh)
            out.append((v/R,-z/R**3*v+(vz*zz+vw*zw)/R,-w/R**3*v+(vz*zw+vw*ww)/R))
        (x,xz,xw),(c,cz,cw)=out;F=(1-x*c)/((1+x)*(1+c));du=lambda a,b:.5*(-(a*c+x*b)/(1-x*c)-a/(1+x)-b/(1+c));dc=lambda a,b:(-2*a/(1+x)**2+2*b/(1+c)**2)/2j
        return .5*np.log(F),du(xz,cz),du(xw,cw),dc(xz,cz),dc(xw,cw),F
    def dok(s,z,w):
        U,Uz,Uw,Hz,Hw,F=s.loc(z,w);q=lambda sg:(.5*(Uz-sg*1j*Uw))**2+(.5*(Hz-sg*1j*Hw))**2/(4*F*F)
        ka=2j*w*q(1);kb=-2j*w*q(-1);return w*Hw/F**2,-w*Hz/F**2,ka+kb,1j*(ka-kb)
    def full(s,z,w):
        R=np.sqrt(z*z+w*w);th=-1j*np.log((z+1j*w)/R);om=k=0
        for x,g in zip(GX,GW):
            t=th*x;a,b=R*np.cos(t),R*np.sin(t);oz,ow,kz,kw=s.dok(a,b);om=om+g*th*(-b*oz+a*ow);k=k+g*th*(-b*kz+a*kw)
        d=s.dok(z,w);return s.loc(z,w)[:3],(om,d[0],d[1]),(k,d[2],d[3])
    def __call__(s,p,z): return [tuple(np.real(x[i]) for i in (0,2,1)) for x in s.full(z,p)]
kerr=lambda e,j:[e*(1j*j*e)**i for i in range(D+1)]
def ts2(e,j):
    p=sqrt(1-j*j);s=e*p/2;c=[]
    for i in range(D+1): c.append(((2 if i==0 else 0)+(2j*j*c[i-1] if i else 0)-(p*c[i-2] if i>1 else 0))/p)
    return [c[i]*s**(i+1) for i in range(D+1)]
def qm_axis(al,d,n=D+2):
    """axis coefficients of the stationary q-metric (1.5) for sigma=1"""
    mulp=lambda a,b:np.convolve(a,b)[:n]; L=np.zeros(n);L[1::2]=2/np.arange(1,n,2)
    def Ap(c):
        r=np.zeros(n);r[0]=1;t=r.copy()
        for i in range(1,n): t=mulp(t,c*L)/i;r=r+t
        return r
    lin=lambda a,b:np.r_[a,b,np.zeros(n-2)]; sh=lambda a:np.r_[0,a[:-1]]
    N=lin(1,-1)-al**2*lin(1,1)+2j*al*sh(Ap(d));De=lin(1,1)-al**2*lin(1,-1)+2j*al*sh(Ap(-d));a=mulp(Ap(-d),N);top=De-a;bot=De+a;c=np.zeros(n,complex)
    for i in range(n): c[i]=(top[i]-sum(c[k]*bot[i-k] for k in range(i)))/bot[0]
    return c[1:]
def qm(al,d):
    c=qm_axis(al,d);M=c[0].real;return (lambda e:[c[i]*(e/M)**(i+1) for i in range(D+1)]),c[1].imag/M**2,-c[2].real/M**3,1/M
def pro(z,w,s): rp,rm=np.hypot(z+s,w),np.hypot(z-s,w);return (rp+rm)/2/s,(rp-rm)/2/s
def qm_E(x,y,d,al,printed=False):
    W=(x*x-1)**(-d);hp=(x+y)**(2*d);hm=(x-y)**(2*d);i=1j*al
    if printed: dp=al**2*(1+x)*hp*hm+i*(y*(hp+hm)+hp-hm);dm=al**2*(1-x)*hp*hm+i*(y*(hp+hm)-hp+hm)
    else: dp=-al**2*(x+1)*W*hp*hm+i*(y*(hp+hm)+hp-hm);dm=-al**2*(x-1)*W*hp*hm+i*(y*(hp+hm)-hp+hm)
    return ((x-1)/(x+1))**d*(x-1+W*dp)/(x+1+W*dm)
say('3. Exterior fields from axis data by the recursion for (3.1), against closed forms (FLOAT, 12 points, e=0.1)')
e=.1;j=.8;ph=np.linspace(.2,2.9,12);rr=np.linspace(.8,2,12);z,w=rr*np.cos(ph),rr*np.sin(ph)
X=Ext(kerr(e,j)).full(z,w);a=j*e;c=e*e-a*a;Rr=z*z+w*w;xx=np.sqrt((Rr+c+np.sqrt((Rr+c)**2-4*c*z*z))/2);y=z/xx;n=xx*xx-e*e+a*a*y*y
ex=(.5*np.log(n/((xx+e)**2+a*a*y*y)),-2*e*a*(xx+e)*(1-y*y)/n,.5*np.log(n/(xx*xx-c*y*y)))
er=max(abs(X[i][0]-ex[i]).max() for i in range(3));ok('Kerr: U, omega, k agree to %.0e'%er,er<1e-10)
E=Ext(ts2(e,j));p=sqrt(1-j*j);x,y=pro(z,w,e*p/2)
xi=(2*p*x*(x*x-1)-2j*j*y*(1-y*y))/(p*p*x**4+j*j*y**4-1-2j*p*j*x*y*(x*x-y*y))
A_=p**4*(x*x-1)**4+j**4*(1-y*y)**4-2*p*p*j*j*(x*x-1)*(1-y*y)*(2*(x*x-1)**2+2*(1-y*y)**2+3*(x*x-1)*(1-y*y));kx=.5*np.log(A_/(p**4*(x*x-y*y)**4))
Rr=np.hypot(z,w);er=max(abs(ev(E.v,z/Rr**2,(w/Rr**2)**2)/Rr-xi).max(),abs(E.full(z,w)[2][0]-kx).max());ok('Tomimatsu-Sato 2: xi, k agree to %.0e'%er,er<1e-10)
AL,DD=-.3,.15;Q=qm(AL,DD);E=Ext(Q[0](e));x,y=pro(z,w,e*Q[3]);q1=qm_E(x,y,DD,AL);er=abs(ev(E.v,z/Rr**2,(w/Rr**2)**2)/Rr-(1-q1)/(1+q1)).max()
ok('stationary q-metric: xi off the axis agrees with (1.5) to %.0e'%er,er<1e-10)
# ---------------------------------------------------------------- 4. stationary q-metric
say('4. Stationary q-metric, formula (1.5)')
from sympy import QQ_I
RG,x,y,d,al,bp,bm=sp.ring('x,y,d,alpha,b_p,b_m',QQ_I);im=RG(QQ_I(0,1))          # b_p,b_m=(x^2-1)^(-d) (x+-y)^(2d)
conj=lambda f:RG.from_dict({k:QQ_I(v.x,-v.y) for k,v in f.items()})
S_=x**2-y**2;x1=x**2-1;y1=1-y**2                                                  # derivations K d/dx, K d/dy with K=(x^2-1)(x^2-y^2)
Dx=lambda f:x1*S_*f.diff(x)+f.diff(bp)*2*d*bp*(x1*(x-y)-x*S_)+f.diff(bm)*2*d*bm*(x1*(x+y)-x*S_)
Dy=lambda f:x1*S_*f.diff(y)+f.diff(bp)*2*d*bp*x1*(x-y)-f.diff(bm)*2*d*bm*x1*(x+y)
def ernst(N,D):
    """E=((x-1)/(x+1))^d N/D; returns the polynomial that vanishes iff Re(E) Lap(E)=(grad E)^2"""
    Qx=2*d*S_*N*D+Dx(N)*D-N*Dx(D);Qy=Dy(N)*D-N*Dy(D)
    L=x1*(2*d*S_*Qx*D+Dx(Qx)*D-2*x*x1*Qx*D-2*Qx*Dx(D))+D*Dy(y1*Qy)+2*y*y1*x1*Qy*D-2*y1*Qy*Dy(D)
    return (N*conj(D)+conj(N)*D)*L-2*conj(D)*(x1*Qx**2+y1*Qy**2)
ok('EXACT: (1.5) solves the Ernst equation identically in x,y,d,alpha',ernst(x-1-al**2*(x+1)*bp*bm+im*al*(y*(bp+bm)+bp-bm),x+1-al**2*(x-1)*bp*bm+im*al*(y*(bp+bm)-bp+bm))==0)
Z0=lambda f:f.subs(d,0);ok('EXACT, control: (7)-(9) of arXiv:1510.04155 as printed fails already at d=0',Z0(ernst(x-1+al**2*(1+x)+2*im*al*y,x+1+al**2*(1-x)+2*im*al*y))!=0)
d,al,s,t=sp.symbols('d alpha sigma t');I=sp.I
LL=lambda c:sp.series(sp.exp(sp.expand(c*2*sum(t**(2*i+1)/sp.Integer(2*i+1) for i in range(3)))),t,0,5).removeO()
nu=sp.expand(1-t-al**2*(1+t)+2*I*al*t*LL(d));de=sp.expand(1+t-al**2*(1-t)+2*I*al*t*LL(-d));aa=sp.expand(LL(-d)*nu)
top,bot=sp.expand(de-aa),sp.expand(de+aa);c=[]
for i in range(5): c.append(sp.simplify((top.coeff(t,i)-sum(c[k]*bot.coeff(t,i-k) for k in range(i)))/bot.coeff(t,0)))
m=s*(1+al**2)/(1-al**2);a=-2*al*s/(1-al**2)
Mo=[m+s*d,I*(m*a+2*a*s*d),sp.Rational(7,3)*s**3*d-s**3*d**3/3+m*s**2-m*s**2*d**2-3*m**2*s*d-m**3,-I*a/3*(-8*s**3*d+2*s**3*d**3-3*m*s**2+9*m*s**2*d**2+12*m**2*s*d+3*m**3)]
ok('EXACT: m_0..m_3 of (1.5) equal the printed moments (13)-(16)',c[0]==0 and all(sp.simplify(c[i+1]*s**(i+1)-Mo[i])==0 for i in range(4)))
m_,a_=sp.symbols('m a',positive=True);sg=sp.sqrt(m_**2-a_**2);M0,J0,M2=m_+sg*d,a_*(m_+2*sg*d),sp.Rational(7,3)*sg**3*d-sg**3*d**3/3+m_*sg**2*(1-d**2)-3*m_**2*sg*d-m_**3
r0=-M0*M2/J0**2;ok('EXACT: -M M_2/J^2 = 1 and its d-derivative = 2 sigma^3/(3 a^2 m) at d=0',sp.simplify(r0.subs(d,0)-1)==0 and sp.simplify(sp.diff(r0,d).subs(d,0)-2*sg**3/(3*a_**2*m_))==0)
def ratio(a,d): s=sqrt(1-a*a);return -(1+s*d)*(7/3*s**3*d-s**3*d**3/3+s*s-s*s*d*d-3*s*d-1)/(a*(1+2*s*d))**2
say('   -M M_2/J^2 for a/m and d; the range of d around 0 with M>0, J/a>0 and (1.3), scanned in steps of 0.001 (FLOAT)')
for a in (.1,.3,.5,.7,.9,.99):
    good=lambda d:1+sqrt(1-a*a)*d>0 and 1+2*sqrt(1-a*a)*d>0 and ratio(a,d)<kap
    lo=hi=0
    while good(lo-.001) and lo>-20: lo-=.001
    while good(hi+.001) and hi<20: hi+=.001
    say('     a/m=%.2f  '%a,' '.join('d=%g: %.3f'%(d_,ratio(a,d_)) for d_ in (-.1,.01,.1,.3)),'  range %s < d < %s'%('%.3f'%lo,'%.3f'%hi if hi<19 else '20 (end of scan)'))
# ---------------------------------------------------------------- 5. residuals at the leading state
def residual(m,e,j,q,theta,X2=None):
    """max |rows 7..12| of the exact problem at Xi_0(j,q)"""
    A=5*j/(2*lam);E=Ext(m);t=np.array(theta,complex);v0p=8*lam**2*A*A/5-27/15-117/25+181/70;v2p=2*q-8*lam**2*A*A*I4
    p2=-(v2p+3*q)/3;p0=-(v0p+.5)/3;h3=3*p2/4;h1=p0+p2/4;X2=2*(kap*j*j-q) if X2 is None else X2;tau=2*(p0+p2+2/3+q)
    Z=np.exp(1j*t);Zb=1/Z;c2=np.cos(2*t);P2=(3*c2+1)/4;y=np.sin(t)**2;h=lambda x:h1*x+h3*x**3;hp=lambda x:h1+3*h3*x*x
    f=lambda x:x+e*e*(.75*x+.25/x+h(x));fp=lambda x:1+e*e*(.75-.25/x**2+hp(x));a,b=f(Z),f(Zb)
    (U,Uz,Uw),(om,oz,ow),(k,kz,kw)=E.full((a+b)/2,(a-b)/2j);dr=lambda gz,gw:(gz-1j*gw)/2*Z*fp(Z)+(gz+1j*gw)/2*Zb*fp(Zb)
    u=h1+h3*c2+2/3+q*P2;ur=2*h1+4*h3*c2+v0p+v2p*P2;b0=(h(Z)-h(Zb))/2j/np.sin(t);kk=(hp(Z)+hp(Zb))/2;Us=-e+e**3*u
    Rr=1+e*e*(.5+b0);F=np.exp(2*Us);mm=np.exp(2*e*e*(.5+kk))/F;Th=np.exp(-2*e)*(1+e**3*tau)
    r=[(e*e*(.5+kk)-k-.5*np.log(fp(Z)*fp(Zb)))/e**2,-2*j-om/y/e**2,6*j-(dr(oz,ow)-2*om)/y/e**2,(Us-U)/e**3,(e+e**3*ur-dr(Uz,Uw))/e**3,
       (1-3.2*e)*(Th/F-1-e**4*F*y*4*j*j*Th/Rr**2)/e**3-y*X2/(mm*Rr**2)]
    return np.array([abs(v).max() for v in r])
say('5. Rows 7 to 12 of the exact problem at Xi_0(j,q), exact exterior, 6 real and 3 complex points of S (FLOAT)')
th=list(np.linspace(.15,1.5,6))+[t_-1j*np.log(9)/2 for t_ in (.3,.9,1.4)];J=.8;qT=J*J+(1-J*J)/4
def run(nm,mf,j,q,small,X2=None):
    a,b=residual(mf(.01),.01,j,q,th,X2),residual(mf(.0025),.0025,j,q,th,X2)
    say('   %-44s e=0.01  '%nm,' '.join('%.1e'%v for v in a));say(' '*48+'e=0.0025',' '.join('%.1e'%v for v in b))
    ok('tends to 0 (order e)' if small else 'control: does not tend to 0',b.max()<.35*a.max() if small else b.max()>.7*a.max() or (b/a).max()>.7)
run('Kerr, q=0.64',lambda e:kerr(e,J),J,J*J,1);run('Tomimatsu-Sato 2, q=0.73',lambda e:ts2(e,J),J,qT,1)
run('stationary q-metric, j=%.4f q=%.4f'%Q[1:3],Q[0],Q[1],Q[2],1)
run('control: Tomimatsu-Sato exterior, Kerr state',lambda e:ts2(e,J),J,J*J,0);run('control: Tomimatsu-Sato exterior, slip of Kerr',lambda e:ts2(e,J),J,qT,0,2*(kap-1)*J*J)
run('control: octupole of full size 0.3 i e^2',lambda e:[e,1j*J*e*e,-.5*e**3,.3j*e**2],J,.5,0)
# ---------------------------------------------------------------- 6. full nonlinear problem, finitely many harmonics
LM,KM=4,11;modes=[(l,k) for l in range(0,LM+1,2) for k in range(KM+1)];nb=len(modes)
def basis(p,z):
    y=p*p;Z=z*z;rho=y+Z;out=[]
    for l,k in modes:
        n=l//2;c=[(-1)**i*factorial(l)/(4**i*factorial(i)**2*factorial(l-2*i)) for i in range(n+1)]
        def S(a,b): return 0*y+sum(ci*factorial(i)/factorial(i-a)*factorial(n-i)/factorial(n-i-b)*y**(i-a)*Z**(n-i-b) for i,ci in enumerate(c) if i>=a and n-i>=b)
        q=np.zeros(k+1);q[k]=1;T=[Ch.chebval(2*rho-1,Ch.chebder(q,r) if r else q)*2**r+0*y for r in range(3)]
        fy=S(1,0)*T[0]+S(0,0)*T[1];fZ=S(0,1)*T[0]+S(0,0)*T[1];fyy=S(2,0)*T[0]+2*S(1,0)*T[1]+S(0,0)*T[2];fZZ=S(0,2)*T[0]+2*S(0,1)*T[1]+S(0,0)*T[2]
        fyZ=S(1,1)*T[0]+(S(1,0)+S(0,1))*T[1]+S(0,0)*T[2];out.append([S(0,0)*T[0],2*p*fy,2*z*fZ,2*fy+4*y*fyy,2*fZ+4*Z*fZZ,4*p*z*fyZ])
    return np.array(out).transpose(1,2,0)
class Jet:
    def __init__(s,a): s.a=a
    def __add__(s,o): return Jet([x+y for x,y in zip(s.a,o.a)]) if isinstance(o,Jet) else Jet([s.a[0]+o]+list(s.a[1:]))
    __radd__=__add__
    def __mul__(s,o):
        if not isinstance(o,Jet): return Jet([o*x for x in s.a])
        f,g=s.a,o.a;return Jet([f[0]*g[0],f[1]*g[0]+f[0]*g[1],f[2]*g[0]+f[0]*g[2],f[3]*g[0]+2*f[1]*g[1]+f[0]*g[3],f[4]*g[0]+2*f[2]*g[2]+f[0]*g[4],f[5]*g[0]+f[1]*g[2]+f[2]*g[1]+f[0]*g[5]])
    __rmul__=__mul__
nL=LM//2+1;NU=5*nb+3*nL+1
rr=.5*(1-np.cos(pi*(np.arange(KM+4)+.5)/(KM+4)));tt=(np.arange(LM//2+3)+.5)/(LM//2+3)*pi/2;Rg,Tg=np.meshgrid(rr,tt);PI,ZI=(Rg*np.sin(Tg)).ravel(),(Rg*np.cos(Tg)).ravel()
tb=(np.arange(10)+.5)/10*pi/2;PB,ZB=np.sin(tb),np.cos(tb);BI,BB=basis(PI,ZI),basis(PB,ZB)
TQ=tb[:,None]+(pi/2-tb[:,None])*GX;WQ=(pi/2-tb[:,None])*GW;PQ,ZQ=np.sin(TQ).ravel(),np.cos(TQ).ravel();BQ=basis(PQ,ZQ)
def fields(x,B,p,z,e):
    ch,al,b,ka,u=[Jet(list(B@c)) for c in x[:5*nb].reshape(5,nb)];o=np.ones_like(p);n=0*p
    P,y,rho=Jet([p,o,n,n,n,n]),Jet([p*p,2*p,n,2*o,n,n]),Jet([p*p+z*z,2*p,2*z,2*o,2*o,n]);sg=1-3.2*e;es=3*e/(4*pi)*sg;c0=sqrt(3*e/(4*pi))*e;b1=.75*rho+(-.25)*(rho*rho)
    return e*(.5*rho+(-1.5))+e**2*(.9*rho+(-.45)*(rho*rho)+(-.45))+e**3*u,e**2*(y*al),P*(1+e**2*(b1+b)),e**2*(b1+ka),y*ch,ch,es,c0,sg
def interior(x,e,B=BI,p=PI,z=ZI,extra=False):
    """residuals of (psi),(omega),(Y),(k),(U) of B 2.3 in the scaling of B 4"""
    U,w,Y,k,s,ch,es,c0,sg=fields(x,B,p,z,e);lc=np.r_[0,x[5*nb:5*nb+nL]];bc=np.r_[0,x[5*nb+nL:5*nb+2*nL]];S=s.a[0];pv=Po.polyval
    q=lambda t:np.sqrt(np.exp(-2*e)*(1+e**3*x[-1])+2*e*e*pv(t,bc));wt=-sqrt(es)*q(S);wp=c0*pv(S,lc);dt=-sqrt(es)*e*e*pv(S,Po.polyder(bc))/q(S)/c0;dp=pv(S,Po.polyder(lc))
    Wt=-sqrt(es)*c0*S*sum(g*q(S*v) for v,g in zip(GX,GW));Wp=c0*c0*pv(S,Po.polyint(lc))
    F=np.exp(2*U.a[0]);m=np.exp(2*k.a[0])/F;y=Y.a[0];o=w.a[0];Gtt,Gtp,Gpp=-1/F+F*o*o/y**2,F*o/y**2,F/y**2
    br=lambda a,b,c,d:Gtt*a*c+Gtp*(a*d+b*c)+Gpp*b*d;g=lambda f,h:f.a[1]*h.a[1]+f.a[2]*h.a[2];lap=lambda f:f.a[3]+f.a[4];ps=c0*s;ww=br(wt,wp,wt,wp);WW=br(Wt,Wp,Wt,Wp)
    Stt=8*pi*wt**2-4*pi*es*F-128*pi**2*Wt**2/y**2;EU=lap(U)+g(Y,U)/y+.5*F*F/y**2*g(w,w)-m/F*Stt
    Ew=F*F/y*(lap(w)+4*g(U,w)-g(Y,w)/y)+16*pi*m*F/y*(wt*(wp+o*wt)-16*pi*Wt*(Wp+o*Wt)/y**2);EY=lap(Y)+8*pi*m*y*(ww+es)-128*pi**2*m*WW/y
    Ek=2*lap(k)-(2*m/F*Stt-.5*F*F*g(w,w)/y**2-2*g(U,U)-lap(Y)/y-256*pi**2*m*WW/y**2-8*pi*g(ps,ps)/y**2-8*pi*m*es);Res=lap(ps)/y-g(Y,ps)/y**2+m*y*br(wt,wp,dt,dp)-16*pi*m/y*br(wt,wp,Wt,Wp)
    R=y/p
    if not extra: return np.concatenate([R*Res/(c0*p),R*Ew/(e*e*F*F*p),EY/(e*e*p),(Ek-EY/y)/e**2,EU/e**3])
    d=lambda f:.5*(f.a[2]-1j*f.a[1]);d2=lambda f:.25*(f.a[4]-f.a[3]-2j*f.a[5])
    return 2*d(k)*d(Y)-d2(Y)-2*y*d(U)**2+F*F*d(w)**2/(2*y)+8*pi*d(ps)**2/y,-.5*(ww+g(ps,ps)/(m*y*y)+es),(Gtt*wt+Gtp*wp)*wp*m*y
def boundary(x,e,ext):
    """rows 6 to 13 of (B 4.8) with the given exterior"""
    U,w,Y,k,s,ch,es,c0,sg=fields(x,BB,PB,ZB,e);Yq=fields(x,BQ,PQ,ZQ,e)[2];dr=lambda f,p,z:f.a[1]*p+f.a[2]*z
    zw=(dr(Yq,PQ,ZQ).reshape(TQ.shape)*WQ).sum(1);Yr,Yt=dr(Y,PB,ZB),Y.a[1]*ZB-Y.a[2]*PB
    key=(id(ext),Y.a[0].tobytes(),zw.tobytes())                       # the exterior depends on the state only through b
    if key not in CACHE:
        if len(CACHE)>4: CACHE.clear()
        CACHE[key]=ext(Y.a[0],zw)
    (Ue,Up,Uz),(we,wp,wz),(ke,kp,kz)=CACHE[key];rad=lambda a,b:a*Yr+b*Yt;y=PB**2;X=Po.polyval(y,x[5*nb+2*nL:-1])
    a=(w.a[0]-we)/y;F=np.exp(2*U.a[0]);m=np.exp(2*k.a[0])/F;R=Y.a[0]/PB;t=np.exp(-2*e)*(1+e**3*x[-1])
    return np.concatenate([ch.a[0],(k.a[0]-ke-.5*np.log(Yr**2+Yt**2))/e**2,a/e**2,((dr(w,PB,ZB)-rad(wp,wz))/y-2*a)/e**2,(U.a[0]-Ue)/e**3,(dr(U,PB,ZB)-rad(Up,Uz))/e**3,
        sg/e**3*(t/F-1-e**4*F*y*(w.a[0]/(e*e*y))**2*t/R**2)-y*X**2/(m*R*R),dr(ch,PB,ZB)-sqrt(e)*X])
CACHE={}
gr,gq=Le.leggauss(20);gr=(gr+1)/2;gq=gq/2;Rk,Ck=np.meshgrid(gr,gr);PK,ZK=(Rk*np.sqrt(1-Ck**2)).ravel(),(Rk*Ck).ravel();WK=(np.outer(gq,gq)*Rk**2).ravel()*4*pi;BK=basis(PK,ZK)
def body(j,q,e,ext,x=None):
    first=x is None;A=5*j/(2*lam);jj=lambda x:np.sin(x)/x**2-np.cos(x)/x;G=lambda r:1-jj(lam*np.sqrt(r))/(np.sqrt(r)*jj(lam));t=np.cos(pi*(np.arange(40)+.5)/40)
    fit=lambda f:np.linalg.lstsq(Ch.chebvander(t,KM),f((t+1)/2),rcond=None)[0]
    if first:
      x=np.zeros(NU);x[:KM+1]=fit(lambda r:A*G(r))
      x[nb:nb+KM+1]=fit(lambda r:12*lam*A*((r-1)/10+(1-G(r))/lam**2-1/lam**2)-2*j);x[5*nb]=lam;x[5*nb+nL]=lam**2*A;x[5*nb+2*nL]=-sqrt(abs(2*(kap*j*j-q)))
    tot=lambda x:np.concatenate([interior(x,e),boundary(x,e,ext)])
    best=1e9
    for n in range(8):
        r=tot(x);res=abs(r).max()
        if not np.isfinite(res) or res>1e4: return best,0,0,p0,0,x        # Newton diverges; best = smallest residual seen
        best=min(best,res);p0=interior(x,e,extra=True)[1].min()
        if n<1+first:
            Jm=np.empty((r.size,NU))
            for i in range(NU): d=np.zeros(NU);d[i]=1e-5;Jm[:,i]=(tot(x+d)-tot(x-d))/2e-5
        x=x-np.linalg.lstsq(Jm,r,rcond=1e-13)[0]
    Th,p,_=interior(x,e,extra=True);_,_,s=interior(x,e,BK,PK,ZK,True);X2=Po.polyval(PB**2,x[5*nb+2*nL:-1])**2
    return abs(tot(x)).max(),abs(Th).max()/e**2,X2.mean(),p.min(),(s/PK*WK).sum()/(j*e*e),x
say('6. Full nonlinear problem solved by Newton with harmonics l<=4 and degree 11 in rho (FLOAT). Theta=0 is not imposed; it and the angular momentum are tests')
say('   exterior                                e       residual  Theta/e^2  mean X^2  min p>0  J_fluid/J')
def show(nm,j,q,e,ext,x=None):
    r=body(j,q,e,ext,x);say('   %-38s %.4f  %.0e     %.0e      %.4f    %s     %.6f'%(nm,e,r[0],r[1],r[2],r[3]>0,r[4]));return r
for nm,mf,j,q in (('prolate, j=0.8, q=-1',lambda e:[e,.8j*e*e,e**3],.8,-1.),('Tomimatsu-Sato 2, j=0.8',lambda e:ts2(e,J),J,qT),('stationary q-metric, d=%g'%DD,Q[0],Q[1],Q[2])):
    rs=[]
    for e in (.01,.005,.0025): rs.append(show(nm,j,q,e,Ext(mf(e)),rs[-1][5] if rs else None))
    XS=rs[0][5] if q==-1 else XS;x0=np.polyfit([sqrt(e) for e in (.01,.005,.0025)],[r[2] for r in rs],2)[2];tg=2*(kap*j*j-q)
    ok('X^2 at e=0 by quadratic extrapolation in e^(1/2): %.4f, (5.2): %.4f'%(x0,tg),abs(x0/tg-1)<.02);ok('residual and Theta/e^2 below 1e-4, p>0, J_fluid=J to 1e-4',all(r[0]<1e-4 and r[1]<1e-4 and r[3]>0 and abs(r[4]-1)<1e-4 for r in rs))
E0=Ext([.01,.8e-4j,1e-6])
def b1(p,z): a,b,(k,kp,kz)=E0(p,z);return a,b,(k+1e-5*p*p,kp+2e-5*p,kz)
def b2(p,z): a,(w,wp,wz),c=E0(p,z);R=np.hypot(p,z);return a,(w+1e-5*p*p*R,wp+1e-5*(2*p*R+p**3/R),wz+1e-5*p*p*z/R),c
r=show('control: k_e not vacuum',.8,-1.,.01,b1,XS);ok('control: Theta/e^2 is not small',r[1]>1e-2)
r=show('control: omega_e not vacuum',.8,-1.,.01,b2,XS);ok('control: angular momentum is wrong',abs(r[4]-1)>1e-2)
r=show('control: q=1.6 > kappa_* j^2=1.32',.8,1.6,.01,Ext([.01,.8e-4j,-1.6e-6]));ok('control: Newton does not converge; smallest residual seen %.1e'%r[0],r[0]>.1)
say('ALL CHECKS PASSED' if not BAD else 'FAILED: '+'; '.join(BAD));sys.stderr.write('time %.0f s\n'%(time.time()-T0));sys.exit(bool(BAD))
