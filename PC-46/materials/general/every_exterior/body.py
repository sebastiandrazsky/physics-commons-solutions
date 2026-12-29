"""One-cell bodies (double precision): Newton solution, by finite harmonics, of the exact body problem of
Sections 2 to 4 of proof.md with a non-Kerr vacuum exterior given by axis data. The equations are coded from (U),(omega),(Y),(k),(psi)
of its Section 2.3 and the matching (B1)-(B4); Theta=0 is NOT imposed and is used as a test."""
import numpy as np, sys, os
from numpy.polynomial import chebyshev as Ch, legendre as Le
from math import factorial, pi, sqrt
NM=14
# ---------- exterior: v = sum c[a,b] zh^a th^b, th = varpi_hat^2
def mul(p,q):
    r=np.zeros((NM+1,NM//2+1),complex)
    for a in range(NM+1):
        for b in range(NM//2+1):
            if a+2*b<=NM and p[a,b]!=0: r[a:,b:]+=p[a,b]*q[:NM+1-a,:NM//2+1-b]
    for a in range(NM+1):
        for b in range(NM//2+1):
            if a+2*b>NM: r[a,b]=0
    return r
A_,B_=np.meshgrid(np.arange(NM+1),np.arange(NM//2+1),indexing='ij')
def sh(p,da,db):   # multiply by zh^da th^db
    r=np.zeros_like(p); r[da:,db:]=p[:NM+1-da,:NM//2+1-db]; return r*(A_+2*B_<=NM)
def dz(p): r=np.zeros_like(p); r[:-1]=(A_*p)[1:]; return r
def dt(p): r=np.zeros_like(p); r[:,:-1]=(B_*p)[:,1:]; return r
def series(m):
    v=np.zeros((NM+1,NM//2+1),complex); v[:len(m),0]=m; N=np.zeros_like(v)
    for it in range(NM):
        vc=v.conj(); vz,vt=dz(v),dt(v)
        rad=lambda p: sh(p,2,0)+sh(p,0,1)
        grad2=mul(vz,vz)+4*sh(mul(vt,vt),0,1)
        br=mul(v,v)+2*mul(v,(A_+2*B_)*v)+rad(grad2)
        N=-2*mul(vc,br)+rad(mul(mul(v,vc),N))
        for b in range(1,NM//2+1):
            for a in range(NM+1-2*b): v[a,b]=(N[a,b-1]-(a+2)*(a+1)*(v[a+2,b-1] if a+2<=NM else 0))/(4*b*b)
    return v
def poly(p,x,t): return np.einsum('ab,a...,b...->...',p,np.array([x**i for i in range(NM+1)]),np.array([t**i for i in range(NM//2+1)]))
gx,gw=Le.leggauss(14); gx=(gx+1)/2; gw=gw/2
class Ext:
    def __init__(s,m): s.v=series(m); s.vz=dz(s.v); s.vt=dt(s.v)
    def E(s,R,th):      # returns U,chi and (d_R, d_th)
        h=1/R; zc=h*np.cos(th); pc=h*np.sin(th); t=pc**2
        v=poly(s.v,zc,t); vz=poly(s.vz,zc,t); vp=2*pc*poly(s.vt,zc,t)
        vh=np.cos(th)*vz+np.sin(th)*vp; vth=h*(-np.sin(th)*vz+np.cos(th)*vp)
        xi=h*v; xR=-h*h*(v+h*vh); xt=h*vth
        E=(1-xi)/(1+xi); f=-2/(1+xi)**2; ER,Et=f*xR,f*xt; F=E.real
        return .5*np.log(F),E.imag,ER.real/(2*F),Et.real/(2*F),ER.imag,Et.imag,F
    def __call__(s,p,z):  # U,w,k with d_varpi,d_z
        R=np.hypot(p,z); th=np.arctan2(p,z)
        U,X,UR,Ut,XR,Xt,F=s.E(R,th); S,C=np.sin(th),np.cos(th)
        # d_theta omega and d_theta k at fixed R integrated from the axis
        def grads(R,th):
            U,X,UR,Ut,XR,Xt,F=s.E(R,th); S,C=np.sin(th),np.cos(th)
            Up,Uz=S*UR+C*Ut/R,C*UR-S*Ut/R; Xp,Xz=S*XR+C*Xt/R,C*XR-S*Xt/R; Y=R*S
            wp,wz=-Y/F**2*Xz,Y/F**2*Xp
            kz=2j*Y*((.5*(Uz-1j*Up))**2+(.5*(Xz-1j*Xp))**2/(4*F*F))
            return Up,Uz,wp,wz,-2*kz.imag,2*kz.real
        w=0;k=0
        for x,g in zip(gx,gw):
            t=x*th; q=grads(R,t); dth=lambda a,b: R*(np.cos(t)*a-np.sin(t)*b)
            w=w+g*th*dth(q[2],q[3]); k=k+g*th*dth(q[4],q[5])
        q=grads(R,th)
        return (U,q[0],q[1]),(w,q[2],q[3]),(k,q[4],q[5])
def kerr(M,a,p,z):
    c2=M*M-a*a;R2=p*p+z*z;X=np.sqrt((R2+c2+np.sqrt((R2+c2)**2-4*c2*z*z))/2);y=z/X
    n=X*X-M*M+a*a*y*y
    return .5*np.log(n/((X+M)**2+a*a*y*y)),-2*M*a*(X+M)*(1-y*y)/n,.5*np.log(n/(X*X-c2*y*y))
# ---------- interior basis r^l P_l * T_k(2rho-1)
LM,KM=[int(i) for i in os.environ.get('LK','8,8').split(',')]
modes=[(l,k) for l in range(0,LM+1,2) for k in range(KM+1)]; nb=len(modes)
def basis(p,z):
    y=p*p;Z=z*z;rho=y+Z;out=[]
    for l,k in modes:
        n=l//2; c=[(-1)**i*factorial(l)/(4**i*factorial(i)**2*factorial(l-2*i)) for i in range(n+1)]
        def S(a,b): # d_y^a d_Z^b
            r=0
            for i,ci in enumerate(c):
                j=n-i
                if i>=a and j>=b: r=r+ci*factorial(i)/factorial(i-a)*factorial(j)/factorial(j-b)*y**(i-a)*Z**(j-b)
            return r+0*y
        e=np.zeros(k+1);e[k]=1
        T=[Ch.chebval(2*rho-1,Ch.chebder(e,d) if d else e)*2**d+0*y for d in range(3)]
        f=S(0,0)*T[0]; fy=S(1,0)*T[0]+S(0,0)*T[1]; fZ=S(0,1)*T[0]+S(0,0)*T[1]
        fyy=S(2,0)*T[0]+2*S(1,0)*T[1]+S(0,0)*T[2]; fZZ=S(0,2)*T[0]+2*S(0,1)*T[1]+S(0,0)*T[2]
        fyZ=S(1,1)*T[0]+(S(1,0)+S(0,1))*T[1]+S(0,0)*T[2]
        out.append([f,2*p*fy,2*z*fZ,2*fy+4*y*fyy,2*fZ+4*Z*fZZ,4*p*z*fyZ])
    return np.array(out).transpose(1,2,0)  # (6,pts,nb): f,p,z,pp,zz,pz
class Jet:   # value, first and second derivatives
    def __init__(s,a): s.a=a
    def __add__(s,o): return Jet([x+y for x,y in zip(s.a,o.a)]) if isinstance(o,Jet) else Jet([s.a[0]+o]+list(s.a[1:]))
    __radd__=__add__
    def __mul__(s,o):
        if not isinstance(o,Jet): return Jet([o*x for x in s.a])
        f,g=s.a,o.a
        return Jet([f[0]*g[0],f[1]*g[0]+f[0]*g[1],f[2]*g[0]+f[0]*g[2],f[3]*g[0]+2*f[1]*g[1]+f[0]*g[3],
                    f[4]*g[0]+2*f[2]*g[2]+f[0]*g[4],f[5]*g[0]+f[1]*g[2]+f[2]*g[1]+f[0]*g[5]])
    __rmul__=__mul__
nL=nB=nX=LM//2+1; NU=5*nb+nL+nB+nX+1
rr=.5*(1-np.cos(pi*(np.arange(KM+5)+.5)/(KM+5))); tt=(np.arange(LM//2+3)+.5)/(LM//2+3)*pi/2
Rg,Tg=np.meshgrid(rr,tt); PI,ZI=(Rg*np.sin(Tg)).ravel(),(Rg*np.cos(Tg)).ravel()
tb=(np.arange(12)+.5)/12*pi/2; PB,ZB=np.sin(tb),np.cos(tb)
BI,BB=basis(PI,ZI),basis(PB,ZB)
# Re f on S: integral of d_r Y from theta to pi/2
TQ=tb[:,None]+(pi/2-tb[:,None])*gx; WQ=(pi/2-tb[:,None])*gw
BQ=basis(np.sin(TQ).ravel(),np.cos(TQ).ravel())
def crd(p,z): o=np.ones_like(p);n=0*p; return Jet([p,o,n,n,n,n]),Jet([p*p,2*p,n,2*o,n,n]),Jet([p*p+z*z,2*p,2*z,2*o,2*o,n])
def fields(x,B,p,z,e):
    c=x[:5*nb].reshape(5,nb); ch,al,b,ka,u=[Jet(list(B@c[i])) for i in range(5)]
    P,y,rho=crd(p,z); mu=sqrt(e); sg=1-3.2*e; es=3*e/(4*pi)*sg; c0=sqrt(3*e/(4*pi))*e
    b1=.75*rho+(-.25)*(rho*rho)
    U=e*(.5*rho+(-1.5))+e**2*(.9*rho+(-.45)*(rho*rho)+(-.45))+e**3*u
    w=e**2*(y*al); R=1+e**2*(b1+b); Y=P*R; k=e**2*(b1+ka); s=y*ch
    return U,w,Y,k,s,ch,es,c0,sg
def laws(x,s,e,es,c0):
    lc=np.concatenate([[0],x[5*nb:5*nb+nL]]);bc=np.concatenate([[0],x[5*nb+nL:5*nb+nL+nB]]);tau=x[-1]
    pv=np.polynomial.polynomial; th=np.exp(-2*e)*(1+e**3*tau)
    q=lambda t: np.sqrt(th+2*e*e*pv.polyval(t,bc))
    wt=-sqrt(es)*q(s); wp=c0*pv.polyval(s,lc)
    dwt=-sqrt(es)*e*e*pv.polyval(s,pv.polyder(bc))/q(s)/c0; dwp=pv.polyval(s,pv.polyder(lc))
    Wt=-sqrt(es)*c0*s*sum(g*q(s*v) for v,g in zip(gx,gw)); Wp=c0*c0*pv.polyval(s,pv.polyint(lc))
    return wt,wp,dwt,dwp,Wt,Wp
def interior(x,e,B=BI,p=PI,z=ZI,extra=False):
    U,w,Y,k,s,ch,es,c0,sg=fields(x,B,p,z,e)
    wt,wp,dt_,dp_,Wt,Wp=laws(x,s.a[0],e,es,c0)
    F=np.exp(2*U.a[0]);m=np.exp(2*k.a[0])/F;y=Y.a[0];o=w.a[0]
    Gtt,Gtp,Gpp=-1/F+F*o*o/y**2,F*o/y**2,F/y**2
    br=lambda a,b,c,d: Gtt*a*c+Gtp*(a*d+b*c)+Gpp*b*d
    g=lambda f,h: f.a[1]*h.a[1]+f.a[2]*h.a[2]; lap=lambda f:f.a[3]+f.a[4]
    ps=c0*s; ww=br(wt,wp,wt,wp);WW=br(Wt,Wp,Wt,Wp)
    Stt=8*pi*wt**2-4*pi*es*F-128*pi**2*Wt**2/y**2
    EU=lap(U)+g(Y,U)/y+.5*F*F/y**2*g(w,w)-m/F*Stt
    Ew=F*F/y*(lap(w)+4*g(U,w)-g(Y,w)/y)+16*pi*m*F/y*(wt*(wp+o*wt)-16*pi*Wt*(Wp+o*Wt)/y**2)
    EY=lap(Y)+8*pi*m*y*(ww+es)-128*pi**2*m*WW/y
    Ek=2*lap(k)-(2*m/F*Stt-.5*F*F*g(w,w)/y**2-2*g(U,U)-lap(Y)/y-256*pi**2*m*WW/y**2-8*pi*g(ps,ps)/y**2-8*pi*m*es)
    Res=lap(ps)/y-g(Y,ps)/y**2+m*y*br(wt,wp,dt_,dp_)-16*pi*m/y*br(wt,wp,Wt,Wp)
    R=y/p; r=[R*Res/(c0*p),R*Ew/(e*e*F*F*p),EY/(e*e*p),(Ek-EY/y)/e**2,EU/e**3]
    if not extra: return np.concatenate(r)
    d=lambda f:.5*(f.a[2]-1j*f.a[1]); d2=lambda f:.25*(f.a[4]-f.a[3]-2j*f.a[5])
    Th=2*d(k)*d(Y)-d2(Y)-2*y*d(U)**2+F*F*d(w)**2/(2*y)+8*pi*d(ps)**2/y
    pr=-.5*(ww+g(ps,ps)/(m*y*y)+es)
    return r,Th,pr,(wt,wp,Gtt,Gtp,m,y,es)
def boundary(x,e,ext):
    U,w,Y,k,s,ch,es,c0,sg=fields(x,BB,PB,ZB,e); mu=sqrt(e)
    Yq=fields(x,BQ,np.sin(TQ).ravel(),np.cos(TQ).ravel(),e)[2]
    dr=lambda f,p,z:f.a[1]*p+f.a[2]*z; dth=lambda f:f.a[1]*ZB-f.a[2]*PB
    Yrq=dr(Yq,np.sin(TQ).ravel(),np.cos(TQ).ravel()).reshape(TQ.shape)
    Re=(Yrq*WQ).sum(1); pw,zw=Y.a[0],Re; Yr,Yt=dr(Y,PB,ZB),dth(Y)
    (Ue,Up,Uz),(we,wp_,wz),(ke,kp,kz)=ext(pw,zw)
    rad=lambda a,b:a*Yr+b*Yt      # d_r of g(f): d_r Im f=Y_r, d_r Re f=Y_theta
    y=PB**2; X=np.polynomial.polynomial.polyval(y,x[5*nb+nL+nB:5*nb+nL+nB+nX]); tau=x[-1]
    a=(w.a[0]-we)/y; ar=(dr(w,PB,ZB)-rad(wp_,wz))/y-2*a
    F=np.exp(2*U.a[0]);m=np.exp(2*k.a[0])/F;R=Y.a[0]/PB; al=w.a[0]/(e*e*y); th=np.exp(-2*e)*(1+e**3*tau)
    chi=ch.a[0]; chr_=dr(ch,PB,ZB)
    return np.concatenate([chi,(k.a[0]-ke-.5*np.log(Yr**2+Yt**2))/e**2,a/e**2,ar/e**2,(U.a[0]-Ue)/e**3,(dr(U,PB,ZB)-rad(Up,Uz))/e**3,
        sg/e**3*(th/F-1-e**4*F*y*al**2*th/R**2)-y*X**2/(m*R*R),chr_-mu*X])
lam=5.76345919689455
j1=lambda x:np.sin(x)/x**2-np.cos(x)/x
KS=25/7-50/lam**2
def fit(f): # radial function of rho in the l=0 modes
    n=40;t=np.cos(pi*(np.arange(n)+.5)/n);return np.linalg.lstsq(Ch.chebvander(t,KM),f((t+1)/2),rcond=None)[0]
def start(j,X0):
    A=5*j/(2*lam);G=lambda q:1-j1(lam*np.sqrt(q))/(np.sqrt(q)*j1(lam))
    x=np.zeros(NU);x[:KM+1]=fit(lambda q:A*G(q))
    x[nb:nb+KM+1]=fit(lambda q:12*lam*A*((q-1)/10+(1-G(q))/lam**2-1/lam**2)-2*j)
    x[5*nb]=lam;x[5*nb+nL]=lam**2*A;x[5*nb+nL+nB]=X0;return x
def total(x,e,ext): return np.concatenate([interior(x,e),boundary(x,e,ext)])
def solve(j,e,ext,X0=-1.5,it=5,x=None,verb=False,reuse=2):
    x=start(j,X0) if x is None else x.copy(); hist=[]
    for n in range(it):
        r=total(x,e,ext); hist.append(abs(r).max())
        if n in (0,1,2):
            J=np.empty((r.size,NU));h=1e-5
            for i in range(NU):
                d=np.zeros(NU);d[i]=h;J[:,i]=(total(x+d,e,ext)-total(x-d,e,ext))/(2*h)
            sv=np.linalg.svd(J,compute_uv=False)
        x=x-np.linalg.lstsq(J,r,rcond=1e-13)[0]
    r=total(x,e,ext);hist.append(abs(r).max())
    if verb: print('   max residual per step',' '.join('%.1e'%h for h in hist),' sv min/max %.1e'%(sv[-1]/sv[0]))
    return x,r
