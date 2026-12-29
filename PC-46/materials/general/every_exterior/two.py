"""Full nonlinear two-cell body (every_exterior.md, Theorem E3) by Newton with finitely many harmonics.
Two separate expansions, F^i on 0<=r<=RI and F^o on RO<=r<=1, free interface = zero set of chi^i, C^1 matching of the five fields there.
Reused from body.py: exterior series Ext, Jet, reduced equations. New: sheets, laws, interface, leading flow (4.1),
and einstein4(): all ten components G_ab-8 pi T_ab of the 4-metric, coded without the reduced equations. Theta=0 is not imposed."""
import os,sys; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__))); sys.dont_write_bytecode=True
import numpy as np; from math import *
from numpy.polynomial import chebyshev as Ch, legendre as Le, polynomial as Po
from scipy.optimize import brentq
from body import Ext,Jet,NM
gx,gw=Le.leggauss(16); gx=(gx+1)/2; gw=gw/2
LAM2=9.095011330476355; LAM1=5.76345919689455
j1=lambda x:np.sin(x)/x**2-np.cos(x)/x
j2=lambda x:(3/x**3-1/x)*np.sin(x)-3*np.cos(x)/x**2
G=lambda r:1-j1(LAM2*r)/(r*j1(LAM2)); dG=lambda r:LAM2*j2(LAM2*r)/(j1(LAM2)*r)
R1=brentq(G,.3,.49); D=dG(R1)
qr,qw=Le.leggauss(60); qr=(qr+1)/2; qw=qw/2
def leading(xx):
    li=xx/R1; C=D*j1(xx)/(li*j2(xx)); ci=lambda r:C-D*R1/(li*j2(xx))*j1(li*r)/r
    I=lambda n:(R1*qw*ci(R1*qr)*(R1*qr)**n).sum(); ro=R1+(1-R1)*qr; O=lambda n:((1-R1)*qw*G(ro)*ro**n).sum()
    return li,C,ci,li*I(4)+LAM2*O(4),4*(C*li**2*I(6)+LAM2**2*O(6))   # l_i,C,chi_i,S,Q
class Ext(Ext):          # U_e without cancellation: rounding e*1e-16 instead of 1e-16 (needed for rows divided by e^3)
    def E(s,R,th):
        q=list(super().E(R,th)); from body import poly
        xi=poly(s.v,np.cos(th)/R,(np.sin(th)/R)**2)/R; a=abs(xi)**2; q[0]=.5*(np.log1p(-a)-np.log1p(2*xi.real+a)); return tuple(q)
def basis(p,z,ls,K,lo,hi,sc,shell=False):   # (r/sc)^l P_l T_k(t), t linear in rho from lo to hi; value,p,z,pp,zz,pz
    y=p*p;Z=z*z;rho=y+Z;c1=2/(hi-lo);t=c1*(rho-lo)-1;out=[]
    TT=[[Ch.chebval(t,Ch.chebder(np.eye(K+1)[k],d) if d else np.eye(K+1)[k])*c1**d+0*y for d in range(3)] for k in range(K+1)]
    for l in ls:
        n=l//2; c=[(-1)**i*factorial(l)/(4**i*factorial(i)**2*factorial(l-2*i))/sc**l for i in range(n+1)]
        def S(a,b):
            r=0*y
            for i,ci in enumerate(c):
                j=n-i
                if i>=a and j>=b: r=r+ci*factorial(i)/factorial(i-a)*factorial(j)/factorial(j-b)*y**(i-a)*Z**(j-b)
            return r
        s00,s10,s01,s20,s02,s11=S(0,0),S(1,0),S(0,1),S(2,0),S(0,2),S(1,1)
        if shell: # radial factor rho^(-l/2) T_k in the outer cell
            h=[rho**(-n),-n*rho**(-n-1.),n*(n+1)*rho**(-n-2.)]; TL=[[h[0]*T[0],h[1]*T[0]+h[0]*T[1],h[2]*T[0]+2*h[1]*T[1]+h[0]*T[2]] for T in TT]
        else: TL=TT
        for T in TL:
            f=s00*T[0]; fy=s10*T[0]+s00*T[1]; fZ=s01*T[0]+s00*T[1]
            fyy=s20*T[0]+2*s10*T[1]+s00*T[2]; fZZ=s02*T[0]+2*s01*T[1]+s00*T[2]; fyZ=s11*T[0]+(s10+s01)*T[1]+s00*T[2]
            out.append([f,2*p*fy,2*z*fZ,2*fy+4*y*fyy,2*fZ+4*Z*fZZ,4*p*z*fyZ])
    return np.array(out).transpose(1,2,0)
def crd(p,z): o=np.ones_like(p);n=0*p; return Jet([p,o,n,n,n,n]),Jet([p*p,2*p,n,2*o,n,n]),Jet([p*p+z*z,2*p,2*z,2*o,2*o,n])
def fields(c,B,p,z,e):
    ch,al,b,ka,u=[Jet(list(B@c[i])) for i in range(5)]; P,y,rho=crd(p,z)
    sg=1-3.2*e; es=3*e/(4*pi)*sg; c0=sqrt(3*e/(4*pi))*e; b1=.75*rho+(-.25)*(rho*rho)
    U=e*(.5*rho+(-1.5))+e**2*(.9*rho+(-.45)*(rho*rho)+(-.45))+e**3*u
    return U,e**2*(y*al),P*(1+e**2*(b1+b)),e**2*(b1+ka),y*ch,ch,es,c0,sg
class Sol:
    def __init__(s,j,q,xx,LM=8,KI=9,KO=16,RI=.50,RO=.44,m=None,ext=None,samelaw=False,freeze=False,shell=0.,a=None):
        s.j,s.q=j,q; s.li,s.C,s.ci,s.S,s.Q=leading(xx); s.a=a or abs(j)/(2*abs(s.S)); s.sg=1 if j*s.S>=0 else -1
        s.T=2*(s.a**2*s.Q-q); s.LM,s.KI,s.KO,s.RI,s.RO=LM,KI,KO,RI,RO; s.ls=list(range(0,LM+1,2)); n=len(s.ls); s.n=n
        s.ni,s.no=n*(KI+1),n*(KO+1); s.m=m; s.ext_=ext; s.freeze=freeze; s.nj=3; s.shell=shell
        s.ix=np.cumsum([0,5*s.ni,5*s.no,n,n,n,1,n]); s.NU=s.ix[-1]     # inner, outer, L^i, B^i, X, tau, interface
        g=lambda N,a,b:a+(b-a)*.5*(1-np.cos(pi*(np.arange(N)+.5)/N))
        nt=n+3; s.th=(np.arange(nt)+.5)/nt*pi/2
        def pts(r): Rg,Tg=np.meshgrid(r,s.th); return (Rg*np.sin(Tg)).ravel(),(Rg*np.cos(Tg)).ravel()
        s.pi=pts(np.sqrt(g(KI+4,0,RI**2))); s.po=pts(np.sqrt(g(KO+4,RO**2,1)))
        s.bi=lambda p,z:basis(p,z,s.ls,KI,0,RI**2,RI); s.bo=lambda p,z:basis(p,z,s.ls,KO,RO**2,1,1.,True)
        s.Bi,s.Bo=s.bi(*s.pi),s.bo(*s.po); nb=n+5; s.tb=(np.arange(nb)+.5)/nb*pi/2; s.setb(s.tb)
        rr=np.linspace(.01,R1,400); s.sm=s.a*abs(rr**2*s.ci(rr)).max()
    def setb(s,tb):
        s.PB,s.ZB=np.sin(tb),np.cos(tb); s.BB=s.bo(s.PB,s.ZB); s.TQ=tb[:,None]+(pi/2-tb[:,None])*gx; s.WQ=(pi/2-tb[:,None])*gw
        s.BQ=s.bo(np.sin(s.TQ).ravel(),np.cos(s.TQ).ravel()); s.tI=tb
    def part(s,x): i=s.ix; return x[:i[1]].reshape(5,-1),x[i[1]:i[2]].reshape(5,-1),x[i[2]:i[3]],x[i[3]:i[4]],x[i[4]:i[5]],x[i[5]],x[i[6]:]
    def start(s):
        x=np.zeros(s.NU); i=s.ix
        def fit(f,K,lo,hi): t=np.cos(pi*(np.arange(50)+.5)/50); return np.linalg.lstsq(Ch.chebvander(t,K),f(np.sqrt(lo+(hi-lo)*(t+1)/2)),rcond=None)[0]
        x[:s.KI+1]=fit(lambda r:s.a*s.ci(r),s.KI,0,s.RI**2); x[i[1]:i[1]+s.KO+1]=fit(lambda r:s.a*G(r),s.KO,s.RO**2,1)
        x[i[2]]=s.sg*s.li; x[i[3]]=s.a*s.C*s.li**2; x[i[4]]=-sqrt(abs(s.T)); return x
    def laws(s,x,sv,e,es,c0,inner):
        _,_,l,b,_,tau,_=s.part(x)
        if inner: k=s.sm**-np.arange(s.n); lc,bc=np.r_[0,l*k],np.r_[0,b*k]
        else: lc,bc=np.array([0,s.sg*LAM2]),np.array([0,s.a*LAM2**2])
        th=exp(-2*e)*(1+e**3*tau); pv=Po.polyval; q=lambda t:np.sqrt(th+2*e*e*pv(t,bc)); r=sqrt(es)
        return -r*q(sv),c0*pv(sv,lc),-r*e*e*pv(sv,Po.polyder(bc))/q(sv)/c0,pv(sv,Po.polyder(lc)),-r*c0*sv*sum(g*q(sv*v) for v,g in zip(gx,gw)),c0*c0*pv(sv,Po.polyint(lc))
    def interior(s,x,e,inner,B=None,P=None,extra=False):
        p,z=P if P is not None else (s.pi if inner else s.po); B=B if B is not None else (s.Bi if inner else s.Bo)
        U,w,Y,k,sj,ch,es,c0,sg=fields(s.part(x)[0 if inner else 1],B,p,z,e); L=s.laws(x,sj.a[0],e,es,c0,inner); wt,wp,dt_,dp_,Wt,Wp=L
        F=np.exp(2*U.a[0]);m=np.exp(2*k.a[0])/F;y=Y.a[0];o=w.a[0]; Gtt,Gtp,Gpp=-1/F+F*o*o/y**2,F*o/y**2,F/y**2
        br=lambda a,b,c,d:Gtt*a*c+Gtp*(a*d+b*c)+Gpp*b*d; g=lambda f,h:f.a[1]*h.a[1]+f.a[2]*h.a[2]; lap=lambda f:f.a[3]+f.a[4]
        ps=c0*sj; ww=br(wt,wp,wt,wp);WW=br(Wt,Wp,Wt,Wp); Stt=8*pi*wt**2-4*pi*es*F-128*pi**2*Wt**2/y**2
        pr=-.5*(ww+g(ps,ps)/(m*y*y)+es)
        if extra=='raw': return U,w,Y,k,ps,L,es,pr
        EU=lap(U)+g(Y,U)/y+.5*F*F/y**2*g(w,w)-m/F*Stt
        Ew=F*F/y*(lap(w)+4*g(U,w)-g(Y,w)/y)+16*pi*m*F/y*(wt*(wp+o*wt)-16*pi*Wt*(Wp+o*Wt)/y**2)
        EY=lap(Y)+8*pi*m*y*(ww+es)-128*pi**2*m*WW/y
        Ek=2*lap(k)-(2*m/F*Stt-.5*F*F*g(w,w)/y**2-2*g(U,U)-lap(Y)/y-256*pi**2*m*WW/y**2-8*pi*g(ps,ps)/y**2-8*pi*m*es)
        Res=lap(ps)/y-g(Y,ps)/y**2+m*y*br(wt,wp,dt_,dp_)-16*pi*m/y*br(wt,wp,Wt,Wp); R=y/p
        r=[R*Res/(c0*p),R*Ew/(e*e*F*F*p),EY/(e*e*p),(Ek-EY/y)/e**2,EU/e**3]
        if not extra: return np.concatenate(r)
        d=lambda f:.5*(f.a[2]-1j*f.a[1]); d2=lambda f:.25*(f.a[4]-f.a[3]-2j*f.a[5])
        return r,2*d(k)*d(Y)-d2(Y)-2*y*d(U)**2+F*F*d(w)**2/(2*y)+8*pi*d(ps)**2/y,pr
    def boundary(s,x,e):
        co=s.part(x)[1]; X_=s.part(x)[4]; tau=s.part(x)[5]; PB,ZB=s.PB,s.ZB; U,w,Y,k,sj,ch,es,c0,sg=fields(co,s.BB,PB,ZB,e); mu=sqrt(e)
        pq,zq=np.sin(s.TQ).ravel(),np.cos(s.TQ).ravel(); Yq=fields(co,s.BQ,pq,zq,e)[2]
        dr=lambda f,p,z:f.a[1]*p+f.a[2]*z; Re=(dr(Yq,pq,zq).reshape(s.TQ.shape)*s.WQ).sum(1); Yr,Yt=dr(Y,PB,ZB),Y.a[1]*ZB-Y.a[2]*PB
        (Ue,Up,Uz),(we,wp_,wz),(ke,kp,kz)=s.ext(Y.a[0],Re); rad=lambda a,b:a*Yr+b*Yt
        y=PB**2; X=Po.polyval(y,X_); a=(w.a[0]-we)/y; ar=(dr(w,PB,ZB)-rad(wp_,wz))/y-2*a
        F=np.exp(2*U.a[0]);m=np.exp(2*k.a[0])/F;R=Y.a[0]/PB; al=w.a[0]/(e*e*y); th=exp(-2*e)*(1+e**3*tau); u=s.BB[0]@co[4]
        return np.concatenate([ch.a[0],(k.a[0]-ke-.5*np.log(Yr**2+Yt**2))/e**2,a/e**2,ar/e**2,(U.a[0]-Ue)/e**3,(dr(U,PB,ZB)-rad(Up,Uz))/e**3,
            sg/e**3*(np.expm1(log1p(e**3*tau)-2*e**3*u)-e**4*F*y*al**2*th/R**2)-y*X**2/(m*R*R),dr(ch,PB,ZB)-mu*X])
    def rI(s,x,t): return R1*np.sqrt(1+sum(c*Le.legval(np.cos(t),np.eye(l+1)[l]) for c,l in zip(s.part(x)[6],s.ls)))
    def interface(s,x,e,full=False):
        ci,co=s.part(x)[:2]; r=s.rI(x,s.tI); p,z=r*np.sin(s.tI),r*np.cos(s.tI); key=s.part(x)[6].tobytes()
        if getattr(s,'key',None)!=(key,len(s.tI)): s.key=(key,len(s.tI)); s.II=(s.bi(p,z),s.bo(p,z))
        A,B=s.II; Fi=np.einsum('dpn,fn->dfp',A,ci); Fo=np.einsum('dpn,fn->dfp',B,co); J=Fo-Fi; n=(J[1]*p+J[2]*z)/r; n[3]-=s.shell
        if full: return Fi[0,0],J,r
        return np.concatenate([Fi[0,0],J[0].ravel(),n.ravel()])
    def total(s,x,e): return [s.interior(x,e,True),s.interior(x,e,False),s.boundary(x,e),s.interface(x,e)]
    def jac(s,x,e):
        r=s.total(x,e); o=np.cumsum([0]+[v.size for v in r]); J=np.zeros((o[-1],s.NU)); i=s.ix
        f=[lambda x:s.interior(x,e,True),lambda x:s.interior(x,e,False),lambda x:s.boundary(x,e),lambda x:s.interface(x,e)]
        dep=[(0,3),(1,2,3),(0,),(0,),(2,),(0,1,2),(3,)]
        for b in range(7):
            h=(3e-2,3e-2,1e-3,1e-2,1e-3,1e-2,1e-4)[b]   # large steps: fields enter almost polynomially, rounding noise ~1e-16/e^2/h
            for c in range(i[b],i[b+1]):
                d=np.zeros(s.NU);d[c]=h
                for q in dep[b]: J[o[q]:o[q+1],c]=(f[q](x+d)-f[q](x-d))/(2*h)
        return J
    def solve(s,e,x=None,it=7,verb=False):
        s.ext=s.ext_(e) if s.ext_ else Ext(s.m(e) if s.m else [e,1j*s.j*e**2,-s.q*e**3]); x=s.start() if x is None else x.copy(); H=[]
        free=np.ones(s.NU,bool)
        if s.freeze: free[s.ix[2]:s.ix[4]]=False     # control: inner laws kept at their leading form
        for n in range(it):
            r=np.concatenate(s.total(x,e)); H.append(abs(r).max())
            if not np.isfinite(H[-1]) or (n>3 and H[-1]>.5*H[-2]): break
            if n<s.nj: J=s.jac(x,e)[:,free]
            dx=np.linalg.lstsq(J,r,rcond=1e-13)[0]; x[free]-=dx
        s.hist=H; s.sv=np.linalg.svd(J,compute_uv=False) if verb else None; return x
def einstein4(raw,sigma=-1):
    """max over points of |G_ab-8 pi T_ab| (index order t,phi,p,z; phi rows divided by Y), metric g_AB(dx+K)(dx+K)+m(dp^2+dz^2)."""
    U,w,Y,k,ps,(wt,wp,dwt,dwp,Wt,Wp),es,pr=raw; n=wt.size
    F=ex(2*U); iF=ex(-2*U); m=ex(2*(k+(-1)*U)); gtt=(-1)*F; gtp=F*w; gpp=Y*Y*iF+(-1)*(F*w*w)
    val=np.zeros((4,4,n)); d1=np.zeros((4,4,4,n)); d2=np.zeros((4,4,4,4,n))
    def put(a,b,jt):
        for A,B in {(a,b),(b,a)}: val[A,B]=jt.a[0]; d1[2,A,B],d1[3,A,B]=jt.a[1],jt.a[2]; d2[2,2,A,B],d2[3,3,A,B]=jt.a[3],jt.a[4]; d2[2,3,A,B]=d2[3,2,A,B]=jt.a[5]
    put(0,0,gtt);put(0,1,gtp);put(1,1,gpp);put(2,2,m);put(3,3,m)
    # K^A = K^A_z dz with K_z=0 at the point, d_p K_z=f^A, d_p d_p K_z=f^A_p, d_p d_z K_z=f^A_z ; f^A=sigma 16 pi m/Y g^{AB}W_B
    first=lambda j:np.array(j.a[:3]); mulf=lambda a,b:np.array([a[0]*b[0],a[1]*b[0]+a[0]*b[1],a[2]*b[0]+a[0]*b[2]])
    Wf=[np.array([W,wv*ps.a[1],wv*ps.a[2]]) for W,wv in ((Wt,wt),(Wp,wp))]; f_,w_,y_,m_=map(first,(F,w,Y,m))
    iy=np.array([1/y_[0],-y_[1]/y_[0]**2,-y_[2]/y_[0]**2]); fy2=mulf(f_,mulf(iy,iy)); i11=mulf(fy2,w_); i00=mulf(i11,w_)-first(iF); c=16*pi*sigma*mulf(m_,iy)
    f=[mulf(c,mulf(i00,Wf[0])+mulf(i11,Wf[1])),mulf(c,mulf(i11,Wf[0])+mulf(fy2,Wf[1]))]
    gAB=[[gtt,gtp],[gtp,gpp]]
    for A in range(2):
        a0=sum(gAB[A][B].a[0]*f[B][0] for B in range(2)); app=sum(gAB[A][B].a[0]*f[B][1]+2*gAB[A][B].a[1]*f[B][0] for B in range(2)); apz=sum(gAB[A][B].a[0]*f[B][2]+gAB[A][B].a[2]*f[B][0] for B in range(2))
        for a,b in ((A,3),(3,A)): d1[2,a,b]=a0; d2[2,2,a,b]=app; d2[2,3,a,b]=d2[3,2,a,b]=apz
    d2[2,2,3,3]+=2*sum(gAB[A][B].a[0]*f[A][0]*f[B][0] for A in range(2) for B in range(2))
    gi=np.linalg.inv(val.transpose(2,0,1)).transpose(1,2,0); E=np.einsum
    G1=.5*(E('bdcn->dbcn',d1)+E('cdbn->dbcn',d1)-E('dbcn->dbcn',d1)); Gam=E('adn,dbcn->abcn',gi,G1)
    dG1=.5*(E('ebdcn->edbcn',d2)+E('ecdbn->edbcn',d2)-E('edbcn->edbcn',d2)); dgi=-E('abn,ebcn,cdn->eadn',gi,d1,gi)
    dGam=E('eadn,dbcn->eabcn',dgi,G1)+E('adn,edbcn->eabcn',gi,dG1)
    Ric=E('aabcn->bcn',dGam)-E('caabn->bcn',dGam)+E('aadn,dbcn->bcn',Gam,Gam)-E('acdn,dabn->bcn',Gam,Gam)
    Gt=Ric-.5*val*E('abn,abn->n',gi,Ric); W=np.array([wt,wp,-ps.a[2]/Y.a[0],ps.a[1]/Y.a[0]]); Tm=8*pi*(E('an,bn->abn',W,W)+pr*val)
    sc=np.array([np.ones(n),1/Y.a[0],np.ones(n),np.ones(n)]); res=np.abs((Gt-Tm)*sc[:,None]*sc[None]).max(-1); siz=np.abs(Tm*sc[:,None]*sc[None]).max(-1); return res,siz,E('abn,an,bn->n',gi,W,W)+es+2*pr
def ex(j): a=j.a; E=np.exp(a[0]); return Jet([E,E*a[1],E*a[2],E*(a[3]+a[1]**2),E*(a[4]+a[2]**2),E*(a[5]+a[1]*a[2])])
def test(s,x,e):   # everything at points that are not collocation points, each sheet only on its own cell
    rng=np.random.default_rng(1); th=np.arcsin(np.linspace(.05,.9999,23)); rI=s.rI(x,th); o={}; ei=[]; p=[]; th4=[]
    for inner in (True,False):
        fr=np.linspace(.04,1,17); r=(rI[:,None]*fr if inner else rI[:,None]+(1-rI[:,None])*np.linspace(0,1,24)); P=((r*np.sin(th)[:,None]).ravel(),(r*np.cos(th)[:,None]).ravel())
        B=(s.bi if inner else s.bo)(*P); rr,Th,pr=s.interior(x,e,inner,B,P,True); raw=s.interior(x,e,inner,B,P,'raw')
        o['rows_i' if inner else 'rows_o']=[abs(v).max() for v in rr]; th4.append(abs(Th).max()/e**2); ei.append(einstein4(raw)[:2]+(einstein4(raw,1)[0],))
        p.append((2*pr/(3*e/(4*pi)*(1-3.2*e))/e/np.maximum(1-P[0]**2-P[1]**2,1e-9))[P[0]**2+P[1]**2<.999])
        if inner: sI=P[0]**2*(B[0]@s.part(x)[0][0]); o['s_in']=(sI.min(),sI.max())
        else: sO=P[0]**2*(B[0]@s.part(x)[1][0]); o['s_out']=(sO.min(),sO.max())
    keep=(s.tb,); s.setb(np.linspace(.03,pi/2-.02,31)); o['bd']=[abs(v).max() for v in s.boundary(x,e).reshape(8,-1)]; c0,J,r=s.interface(x,e,True)
    o['chi_I']=abs(c0).max(); o['jump0']=abs(J[0]).max(1); o['jump1']=np.maximum(abs(J[1]),abs(J[2])).max(1); o['jump2chi']=abs(J[3]+J[4])[0].mean(); s.setb(keep[0])
    o['rI']=(rI.min(),rI.max()); X=Po.polyval(np.linspace(0,1,60),s.part(x)[4]); o['X2']=((X**2).min(),(X**2).mean(),(X**2).max()); o['Th']=max(th4); o['p']=(min(v.min() for v in p),max(v.max() for v in p)); o['E']=ei; return o

def Jfluid(s,x,e):   # integral of T^t_phi over both cells, divided by e^2
    q,w=Le.leggauss(28); q=(q+1)/2; w=w/2; th=np.arccos(q); rI=s.rI(x,th); tot=0
    for inner in (True,False):
        lo,hi=(0*rI,rI) if inner else (rI,0*rI+1); r=lo[:,None]+(hi-lo)[:,None]*q; W=(w[:,None]*w*(hi-lo)[:,None]*r**2).ravel(); P=((r*np.sin(th)[:,None]).ravel(),(r*np.cos(th)[:,None]).ravel())
        U,om,Y,k,ps,L,es,pr=s.interior(x,e,inner,(s.bi if inner else s.bo)(*P),P,'raw'); F=np.exp(2*U.a[0]); m=np.exp(2*k.a[0])/F; y=Y.a[0]
        tot+=(((-1/F+F*om.a[0]**2/y**2)*L[0]+F*om.a[0]/y**2*L[1])*L[1]*m*y/P[0]*W).sum()*4*pi
    return tot/e**2
def ts2(e,qq):   # axis data of Tomimatsu-Sato delta=2
    p=sqrt(1-qq*qq);s=e*p/2;m=np.zeros(NM+1,complex)
    for n in range(NM+1): m[n]=((2*s/p) if n==0 else 0)+(2j*qq*s/p*m[n-1] if n>=1 else 0)-(s*s*m[n-2] if n>=2 else 0)
    return m
def curzon(e): m=np.zeros(NM+1,complex); m[[0,2,4,6,8]]=[e,-e**3/3,2*e**5/15,-17*e**7/315,62*e**9/2835]; return m
