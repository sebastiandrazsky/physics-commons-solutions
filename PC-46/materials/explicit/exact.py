# Exact identities for rows.py (Section 2 of explicit.md). [B ..] = formula of proof.md. All arithmetic is exact, in Laurent polynomials with rational coefficients.
# (a) interior() and pressure() are the formulas [B 4.4] and [B 2.5] after the substitutions [B 4.1].  (b) Lemma 2.1: low orders in e.
from fractions import Fraction as Q
from rows import *
class L:                                      # Laurent polynomial: {((name,exponent),...): coefficient}
    __slots__=('d',)
    def __init__(s,d): s.d=d
    @staticmethod
    def of(x):
        if isinstance(x,L): return x
        x=Q(x); return L({():x} if x else {})
    def __add__(s,o):
        o=L.of(o); r=dict(s.d)
        for k,v in o.d.items():
            w=r.get(k,0)+v
            if w: r[k]=w
            else: r.pop(k,None)
        return L(r)
    __radd__=__add__
    def __neg__(s): return L({k:-v for k,v in s.d.items()})
    def __sub__(s,o): return s+(-L.of(o))
    def __rsub__(s,o): return L.of(o)-s
    def __mul__(s,o):
        o=L.of(o); r={}
        for a,x in s.d.items():
            da=dict(a)
            for b,y in o.d.items():
                m=dict(da)
                for n,e in b:
                    e+=m.get(n,0)
                    if e: m[n]=e
                    else: del m[n]
                k=tuple(sorted(m.items())); w=r.get(k,0)+x*y
                if w: r[k]=w
                else: r.pop(k,None)
        return L(r)
    __rmul__=__mul__
    def inv(s):                               # only monomials are inverted
        assert len(s.d)==1,"not a monomial"; (k,v),=s.d.items(); return L({tuple((n,-e) for n,e in k):1/v})
    def __truediv__(s,o): return s*L.of(o).inv()
    def __rtruediv__(s,o): return L.of(o)*s.inv()
    def __pow__(s,n):
        r=L.of(1)
        for _ in range(n): r=r*s
        return r
    def __eq__(s,o): return not (s-o).d
    def __ne__(s,o): return bool((s-o).d)
def v(n): return L({((n,1),):Q(1)})
def replace(p,n,step,poly,base):              # p has powers of n; n^step=poly. result: p*n^(step*base) with n^step replaced
    r=L.of(0)
    for k,c in p.d.items():
        m=dict(k); e=m.pop(n,0)+step*base; assert e>=0; t=L({tuple(sorted(m.items())):c})
        r=r+t*poly**(e//step)*(v(n)**(e%step))
    return r
e,rho,y=v('e'),v('rho'),v('y'); sgp=1-Q(16,5)*e
names=('chi','al','b','u'); PI=Q(3,4)*e/(v('P')*v('P'))          # P^2=3e/(4 pi)
def g(x,z): return v('g_'+'_'.join(sorted((x,z))))
def root(x):
    if x==sgp: return v('S')                  # S^2=1-16e/5, used at the end
    if x==v('P')**2*sgp: return v('P')*v('S')
    assert len(x.d)==1,"root"; (k,c),=x.d.items(); assert c==1 and all(p%2==0 for _,p in k); return L({tuple((n,p//2) for n,p in k):c})
def expo(x):
    for a,b in((2*v('U'),v('F')),(2*v('k'),v('K')),(2*e,v('E'))):
        if x==a: return b
        if x==-a: return b.inv()
    if x==2*v('k')-2*v('U'): return v('K')/v('F')
    raise ValueError("exp")
class Ex:                                     # operations for rows.py
    def c(s,x): return L.of(x)
    def exp(s,x): return expo(x)
    def sqrt(s,x): return root(x)
    def inv(s,x): return v('S').inv()**2 if x==sgp else x.inv()
class FakeMp:                                 # operations for the formulas of the base text
    mpf=staticmethod(lambda x:L.of(x)); sqrt=staticmethod(root); exp=staticmethod(expo)
def atoms():
    """independent: e,rho,y,chi,al,L1,Lp,Bp,J1,I2,U,k,F=exp(2U),K=exp(2k),E=exp(2e),R,q,H=sqrt(hat tau),P,S. The others are defined so that [B 4.1] holds."""
    a={n:v(n) for n in('chi','al','L1','Lp','Bp','J1','I2')}; a.update(e=e,rho=rho,y=y)
    b1=Q(3,4)*rho-Q(1,4)*rho*rho; H2=v('H')**2
    a['b']=(v('R')-1)/e**2-b1; a['kap']=v('k')/e**2-b1; a['tau']=(H2*v('E')-1)/e**3; a['B']=(v('q')**2-H2)/(2*e**2)
    a['u']=(v('U')-e*(Q(1,2)*rho-Q(3,2))-e**2*(Q(9,10)*rho-Q(9,20)*rho**2-Q(9,20)))/e**3
    a['gr']=g; a['fl']=lambda x:v('f_'+x); a['rd']=lambda x:v('d_'+x); return a
def base(a,mp=FakeMp,pi=PI,spoil=0):
    """[B 4.4] without the second-order parts, written directly from the definitions [B 4.1, 4.2]; and 2p/eps_s from [B 2.5]"""
    e=a['e'];rho,y=a['rho'],a['y']; chi,al,b,kap,u,tau=[a[k] for k in('chi','al','b','kap','u','tau')]
    L1,Lp,B,Bp,J1,I2=[a[k] for k in('L1','Lp','B','Bp','J1','I2')];gr,fl,rd=a['gr'],a['fl'],a['rd']; M=mp.mpf
    sg=1-M(16)/5*e; es=3*e/(4*pi)*sg; c0=mp.sqrt(3*e/(4*pi))*e; th=mp.exp(-2*e)*(1+e**3*tau); q=mp.sqrt(th+2*e*e*B); s=y*chi
    U=e*(rho-3)/2+e**2*(M(9)/10*rho-M(9)/20*rho**2-M(9)/20)+e**3*u; dU=e/2+e**2*(M(9)/10)*(1-rho)
    b1=M(3)/4*rho-rho**2/4; db=M(3)/4-rho/2; R=1+e*e*(b1+b); Y2=y*R*R; F=mp.exp(2*U); k=e*e*(b1+kap); m=mp.exp(2*k)/F; om=e*e*y*al
    ses=mp.sqrt(es); wt=-ses*q; wf=c0*s*L1; Wt=c0*(-ses)*s*(mp.sqrt(th)+e*e*J1); Wf=c0*c0*s*s*I2; wtp=-ses*e*e*Bp/q/c0; wfp=Lp
    Gtt=-1/F+F*om**2/Y2;Gtf=F*om/Y2;Gff=F/Y2; ip=lambda x,z:Gtt*x[0]*z[0]+Gtf*(x[0]*z[1]+x[1]*z[0])+Gff*x[1]*z[1]
    w=(wt,wf);W=(Wt,Wf);wp=(wtp,wfp); Stt=8*pi*wt**2-4*pi*es*F-128*pi**2*Wt**2/Y2
    gUU=dU**2*4*rho+2*dU*e**3*2*rd('u')+e**6*gr('u','u'); glnRU=(e*e*(db*dU*4*rho+db*e**3*2*rd('u')+dU*2*rd('b')+e**3*gr('b','u')))/R
    glnR=lambda f:e*e*(db*2*rd(f)+gr('b',f))/R; lnRf=e*e*(2*db+fl('b'))/R
    dom2=e**4*(y*y*gr('al','al')+4*y*al*y*fl('al')+4*y*al*al); dps2=c0**2*(y*y*gr('chi','chi')+4*y*chi*y*fl('chi')+4*y*chi*chi)
    gf=4*(2*dU+e**3*fl('u'))-lnRf; galg=4*(dU*2*rd('al')+e**3*gr('al','u'))-glnR('al')
    F1=-glnR('chi')-(2+spoil)*chi*lnRf+(m*y*R**2*ip(w,wp)-16*pi*m*ip(w,W))/(c0*y)
    F2=galg+(2+spoil)*al*gf+16*pi*m/(e*e*F*y)*(wt*(wf+om*wt)-16*pi*Wt*(Wf+om*Wt)/Y2)
    F3=((6+spoil)*e*e*(1-rho)+8*pi*m*R*(ip(w,w)+es)-128*pi**2*m*ip(W,W)/(y*R))/e**2
    F4=(e*e*(2+spoil)*(3-4*rho)-2*m/F*Stt+F**2*dom2/(2*Y2)+2*gUU+8*pi*dps2/Y2-8*pi*m*ip(w,w)+384*pi**2*m*ip(W,W)/Y2)/e**2
    F5=((3+spoil)*e+e*e*(M(27)/5-9*rho)+glnRU+F**2*dom2/(2*Y2)-m/F*Stt)/e**3
    pe=-(ip(w,w)+dps2/(m*Y2)+es)                       # 2p; to be compared with eps_s*(e(1-rho)+pressure)
    return [F1,F2,F3,F4,F5],pe-spoil*es,es
def zero(p):                                           # uses S^2=1-16e/5
    lo=min([dict(k).get('S',0) for k in p.d]+[0]); return not replace(p,'S',2,sgp,(1-lo)//2).d
def identities(spoil=0):
    a=atoms(); O=Ex(); G=interior(O,a); D,p2,es=base(a,spoil=spoil); r=[zero(x/e**k-y_) for x,y_,k in zip(G,D,KI)]
    return r+[zero(es*(e*(1-rho)+pressure(O,a))-p2)]
# ---- (b) power series in e with coefficients in the Laurent polynomials
class Ser:
    N=4
    def __init__(s,c): s.c=(list(c)+[L.of(0)]*s.N)[:s.N]
    def _o(s,o): return o if isinstance(o,Ser) else Ser([L.of(o)])
    def __add__(s,o): return Ser([a+b for a,b in zip(s.c,s._o(o).c)])
    __radd__=__add__
    def __neg__(s): return Ser([-a for a in s.c])
    def __sub__(s,o): return s+(-s._o(o))
    def __rsub__(s,o): return s._o(o)-s
    def __mul__(s,o):
        o=s._o(o); r=[]
        for k in range(s.N):
            t=L.of(0)
            for i in range(k+1):
                if s.c[i].d and o.c[k-i].d: t=t+s.c[i]*o.c[k-i]
            r.append(t)
        return Ser(r)
    __rmul__=__mul__
    def __pow__(s,k):
        r=Ser([L.of(1)])
        for _ in range(k): r=r*s
        return r
class SerOps:
    def c(s,x): return Ser([L.of(x)]) if not isinstance(x,L) else Ser([x])
    def _f(s,x,a0,co):
        z=x-a0; assert z.c[0]==0,"not a small quantity"; r=Ser([L.of(co[0])]); p=Ser([L.of(1)])
        for k in range(1,Ser.N): p=p*z; r=r+p*co[k]
        return r
    def exp(s,x): return s._f(x,0,[Q(1),Q(1),Q(1,2),Q(1,6)])
    def inv(s,x): return s._f(x,1,[Q(1),Q(-1),Q(1),Q(-1)])
    def ln(s,x): return s._f(x,1,[Q(0),Q(1),Q(-1,2),Q(1,3)])
    def sqrt(s,x): return s._f(x,1,[Q(1),Q(1,2),Q(-1,8),Q(1,16)])
def iwzero(p):                                         # iw=1/(1-T): multiply by (1-T)^n
    n=max([dict(k).get('iw',0) for k in p.d]+[0]); r=L.of(0)
    for k,c in p.d.items():
        m=dict(k); i=m.pop('iw',0); r=r+L({tuple(sorted(m.items())):c})*(1-v('T'))**(n-i)
    return not r.d
def orders(spoil=0):
    X=SerOps(); a={k:Ser([v(k)]) for k in('chi','al','b','kap','u','tau','L1','Lp','B','Bp','J1','I2','rho','y','H1','H2','Hs','Hs2','dh','dhb','Bs','X','T','iw')}
    a['e']=Ser([L.of(0),L.of(1)]); a['gr']=lambda x,z:Ser([g(x,z)]); a['fl']=lambda x:Ser([v('f_'+x)]); a['rd']=lambda x:Ser([v('d_'+x)])
    def cmp(G,G0,KK): return [all(iwzero(u.c[i]) for i in range(k)) and iwzero(u.c[k]-w.c[0]-spoil) for u,w,k in zip(G,G0,KK)]
    r=cmp(interior(X,a),interior0(X,a),KI); p=pressure(X,a).c[:2]; r+=[not p[0].d and not (p[1]+spoil).d]
    a['Ti']=Ser([v('T').inv()]); a['y']=Ser([(v('T')-2+v('T').inv())*Q(-1,4)]); j=v('j')
    class SJ(SerOps):                                  # c() must also accept the symbol j
        pass
    return r,cmp(surface(SJ(),a,j),surface0(SJ(),a,j),KS)
if __name__=="__main__":
    print("(a) five interior rows and the pressure:",identities()," control:",identities(1))
    print("(b) orders, interior+pressure and surface:",*orders()," control:",*orders(1))
