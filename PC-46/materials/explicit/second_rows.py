# Second version of the rows of the exact problem, from the formulas (3.1), (4.1), (4.2), (4.4), (4.8), (13.1) of proof.md. Uses no other program.
# V-derivatives on S by dual numbers.  Two arithmetics: Ser = exact power series in e with Fraction
# coefficients (test of the leading parts), Maj = majorants in ball arithmetic.
from fractions import Fraction as Q
from flint import arb
NT=7
class Ser:
    def __init__(s,c): s.c=(list(c)+[Q(0)]*NT)[:NT]
    @staticmethod
    def k(x): return Ser([Q(x)])
    def _o(s,o): return o if isinstance(o,Ser) else Ser.k(o)
    def __add__(s,o):
        if isinstance(o,Dual): return NotImplemented
        o=s._o(o); return Ser([a+b for a,b in zip(s.c,o.c)])
    __radd__=__add__
    def __neg__(s): return Ser([-a for a in s.c])
    def __sub__(s,o):
        if isinstance(o,Dual): return NotImplemented
        return s+(-s._o(o))
    def __rsub__(s,o): return s._o(o)-s
    def __mul__(s,o):
        if isinstance(o,Dual): return NotImplemented
        o=s._o(o); r=[Q(0)]*NT
        for i,a in enumerate(s.c):
            if a:
                for j in range(NT-i): r[i+j]+=a*o.c[j]
        return Ser(r)
    __rmul__=__mul__
    def comp(s,co):     # sum co_k z^k, z without constant term
        assert s.c[0]==0; r=Ser.k(0); p=Ser.k(1)
        for c in co: r=r+c*p; p=p*s
        return r
def fact(n):
    r=1
    for i in range(2,n+1): r*=i
    return r
class Maj:
    def __init__(s,v): s.v=v if isinstance(v,arb) else arb(v)
    @staticmethod
    def k(x): x=Q(x); return Maj(arb(abs(x.numerator))/arb(x.denominator))
    def _o(s,o): return o if isinstance(o,Maj) else Maj.k(o)
    def __add__(s,o):
        if isinstance(o,Dual): return NotImplemented
        return Maj(s.v+s._o(o).v)
    __radd__=__add__; __rsub__=__add__
    def __sub__(s,o): return s.__add__(o)
    def __mul__(s,o):
        if isinstance(o,Dual): return NotImplemented
        return Maj(s.v*s._o(o).v)
    __rmul__=__mul__
    def __neg__(s): return s
MAXZ=[arb(0)]
def _z(x):
    z=x.v-1; assert z.lower()>=-arb(10)**-60 and z<arb("0.5"),("C13",z)
    if z>MAXZ[0]: MAXZ[0]=z
    return z
def Exp(x):
    if isinstance(x,Maj): return Maj(x.v.exp())
    return x.comp([Q(1,fact(k)) for k in range(NT)])
def Inv1(x):            # 1/x, x=1+z
    if isinstance(x,Maj): return Maj(1/(1-_z(x)))
    return (x-1).comp([Q((-1)**k) for k in range(NT)])
def Sqrt1(x):
    if isinstance(x,Maj): return Maj(2-(1-_z(x)).sqrt())
    co=[Q(1)]
    for k in range(1,NT): co.append(co[-1]*(Q(1,2)-(k-1))/k)
    return (x-1).comp(co)
def Ln1(x):
    if isinstance(x,Maj): return Maj(-(1-_z(x)).log())
    return (x-1).comp([Q(0)]+[Q((-1)**(k+1),k) for k in range(1,NT)])
class Dual:             # value and V-derivative at a point of S
    def __init__(s,v,d): s.v=v; s.d=d
    def _o(s,o): return o if isinstance(o,Dual) else Dual(o,0)
    def __add__(s,o): o=s._o(o); return Dual(s.v+o.v,s.d+o.d)
    __radd__=__add__
    def __neg__(s): return Dual(-s.v,-s.d)
    def __sub__(s,o): return s+(-s._o(o))
    def __rsub__(s,o): return s._o(o)-s
    def __mul__(s,o): o=s._o(o); return Dual(s.v*o.v,s.v*o.d+s.d*o.v)
    __rmul__=__mul__
def dInv(x): i=Inv1(x.v); return Dual(i,-(i*i*x.d))
def dSqrt(x): r=Sqrt1(x.v); return Dual(r,Q(1,2)*Inv1(r)*x.d)
def dLn(x): return Dual(Ln1(x.v),Inv1(x.v)*x.d)

def common(e,a):
    rho,y=a['rho'],a['y']; e2=e*e; e3=e2*e
    sig=1-Q(16,5)*e; sr=Sqrt1(sig)
    U=e*(Q(1,2)*rho-Q(3,2))+e2*(Q(9,10)*rho-Q(9,20)*rho*rho-Q(9,20))+e3*a['u']
    be=Q(3,4)*rho-Q(1,4)*rho*rho
    R=1+e2*(be+a['b']); k=e2*(be+a['kap'])
    that=Exp(-2*e)*(1+e3*a['tau']); q2=that+2*e2*a['B']; q=Sqrt1(q2)
    F=Exp(2*U); Fi=Exp(-2*U); Ri=Inv1(R)
    return rho,y,e2,e3,sig,sr,U,R,Ri,k,that,q2,q,F,Fi

def interior(e,a):
    """e^k F_i without the Laplacians of the unknown fields; k=0,0,2,2,3"""
    rho,y,e2,e3,sig,sr,U,R,Ri,k,that,q2,q,F,Fi=common(e,a)
    chi,al,L1,Lp,Bp,J1,I2=[a[n] for n in('chi','al','L1','Lp','Bp','J1','I2')]
    gr,fl,rd=a['gr'],a['fl'],a['rd']; I1=Sqrt1(that)+e2*J1
    m=Exp(2*k)*Fi; e4=e2*e2; Ri2=Ri*Ri
    # polynomial parts: p' = d/drho
    dU=e*Q(1,2)+e2*(Q(9,10)-Q(9,10)*rho); dbe=Q(3,4)-Q(1,2)*rho
    g_lnR=lambda f: Ri*e2*(2*dbe*rd(f)+gr('b',f))                   # grad lnR.grad f
    fl_lnR=Ri*e2*(2*dbe+fl('b'))
    g_U=lambda f: 2*dU*rd(f)+e3*gr('u',f)
    fl_U=2*dU+e3*fl('u')
    g_lnR_U=Ri*e2*(4*rho*dbe*dU+2*dbe*e3*rd('u')+2*dU*rd('b')+e3*gr('b','u'))
    g_U_U=4*rho*dU*dU+4*dU*e3*rd('u')+e3*e3*gr('u','u')
    # inverse of G_AB in scaled form
    Gtt=-Fi+e4*F*y*al*al*Ri2; Gtp=F*al*Ri2      # G^{t phi}=e^2 Gtp, G^{phi phi}=F Ri2/y
    F2=F*Ri2
    # 8 pi eps_s=6 e sig ; 8 pi c0 eps_s^(1/2)=6 e^2 sr ; 8 pi c0^2=6 e^3
    ww=6*e*sig*q2*Gtt-12*e4*sr*Gtp*q*y*chi*L1+6*e3*F2*y*chi*chi*L1*L1                 # 8 pi <w,w>
    # <w,w'>/c0 : w_t w_t'=eps_s e^2 B'/c0 , eps_s e^2/c0^2=sig ; w_t'=-eps_s^(1/2) e^2 B'/(c0 q), w_phi'=L'
    wwp=sig*Bp*Gtt-e*sr*Gtp*(q*Lp+e2*y*chi*L1*Bp*Inv1(q))+F2*chi*L1*Lp
    # 16 pi <w,W>/(c0 y): W_t=-c0 eps^(1/2) y chi I1, W_phi=c0^2 y^2 chi^2 I2
    wW=12*e*sig*Gtt*q*chi*I1-12*e4*sr*Gtp*y*chi*chi*(q*I2+L1*I1)+12*e3*F2*y*chi*chi*chi*L1*I2
    # 128 pi^2 <W,W>/y ; (16 pi)^2 c0^2 eps_s = 144 e^4 sig ; (16pi)^2 c0^3 eps^(1/2)=144 e^5 sr ; (16 pi)^2 c0^4=144 e^6
    WW=72*e4*sig*Gtt*y*chi*chi*I1*I1-144*e4*e3*sr*Gtp*y*y*chi*chi*chi*I1*I2+72*e4*e2*F2*y*y*chi*chi*chi*chi*I2*I2
    G1=-g_lnR('chi')-2*chi*fl_lnR+m*R*R*wwp-m*wW
    # row 2: g=4U-lnR
    src=-12*sr*q*chi*L1+12*e*sig*q2*al          # 16 pi w_t(w_phi+om w_t)/(e^2 y)
    # (16 pi)^2 W_t(W_phi+om W_t)/(e^2 y Y^2)
    sr2=-144*e2*chi*I1*Ri2*y*(e*sr*chi*chi*I2-e2*sig*al*chi*I1)
    G2=4*g_U('al')-g_lnR('al')+2*al*(4*fl_U-fl_lnR)+m*Fi*(src-sr2)
    G3=e2*(6-6*rho)+m*R*(ww+6*e*sig)-m*Ri*WW
    om=e4*Ri2*(y*gr('al','al')+4*y*al*fl('al')+4*al*al)
    psi=6*e3*Ri2*(y*gr('chi','chi')+4*y*chi*fl('chi')+4*chi*chi)     # 8 pi |grad psi|^2/Y^2
    # m S_tt/F, S_tt=8 pi w_t^2-4 pi eps_s F-128 pi^2 W_t^2/Y^2
    mS=m*Fi*(6*e*sig*q2-3*e*sig*F-72*e4*sig*y*chi*chi*I1*I1*Ri2)
    G4=e2*(6-8*rho)-2*mS+Q(1,2)*F*F*om+2*g_U_U+psi-m*ww+3*m*Ri2*WW
    G5=3*e+e2*(Q(27,5)-9*rho)+g_lnR_U+Q(1,2)*F*F*om-mS
    return [G1,G2,G3,G4,G5]

def pressure(e,a):
    rho,y,e2,e3,sig,sr,U,R,Ri,k,that,q2,q,F,Fi=common(e,a)
    chi,al,L1=a['chi'],a['al'],a['L1']; gr,fl=a['gr'],a['fl']; Ri2=Ri*Ri; mi=Exp(-2*k)*F
    si=Inv1(sig); sri=Inv1(sr)
    return q2*Fi-1-e*(1-rho)-e2*e2*F*y*al*al*q2*Ri2+2*e3*sri*F*al*q*y*chi*L1*Ri2 \
      -e2*si*Ri2*(F*y*chi*chi*L1*L1+mi*(y*gr('chi','chi')+4*y*chi*fl('chi')+4*chi*chi))

def surface(e,a,j):
    """e^k(row - field part) on S up to sign: A_K, V(A_K), U_K+e, V(U_K)-e/2, k_K+ln|f'|-e^2/2, F12 ; k=0,0,3,3,2,3"""
    T,Ti,iw=a['T'],a['Ti'],a['iw']; e2=e*e; e3=e2*e; j2=j*j
    g1=Q(3,4)+Q(1,4)*T+a['H1']+a['Hs']; g2=Q(3,4)+Q(1,4)*Ti+a['H2']+a['Hs2']           # f/zeta=1+e^2 g
    D1=Q(3,4)-Q(1,4)*T+a['dh']+(1-T)*a['Bs']; D2=Q(3,4)-Q(1,4)*Ti+a['dhb']+(1-Ti)*a['Bs']  # f'=1+e^2 D
    G1=Dual(g1,D1-g1); G2=Dual(g2,0)                      # V(f/zeta)=f'-f/zeta ; V acts on zeta only
    # the small difference g1-g2 with its explicit part, 1/(1-w), Vw=-w
    IW=Dual(iw,-((iw-1)*iw)); f1=1+e2*G1; f2=1+e2*G2
    Rf=1+e2*(G2+(G1-G2)*IW)
    rho=Dual(1,1); zz=Dual(Ti,2*Ti); zb=Dual(T,0)        # zeta^2=1/T, zetabar^2
    R2=rho*(f1*f2); z2=Q(1,4)*(f1*f1*zz+2*rho*(f1*f2)+zb*(f2*f2))
    # R2 as value 1+..., derivative
    c2=e2*(1-j2); a2=e2*j2
    rad=(R2+c2)*(R2+c2)-4*c2*z2; sq=dSqrt(rad); X2=Q(1,2)*(R2+c2+sq); X=dSqrt(X2)
    y2=z2*dInv(X2); N1=X2-e2+a2*y2; N2=(X+e)*(X+e)+a2*y2
    Om=-2*j*(X+e)*dInv(X2-c2)*dInv(N1); A=Rf*Rf*Om
    UK=Q(1,2)*(dLn(N1)-dLn(N2))
    kK=Q(1,2)*(Ln1(N1.v)-Ln1((X2-c2*y2).v))
    s4=kK+Q(1,2)*(Ln1(1+e2*D1)+Ln1(1+e2*D2))-Q(1,2)*e2
    y=a['y']; Ri=Inv1(Rf.v); F=Exp(-2*e+2*e3*a['u']); that=Exp(-2*e)*(1+e3*a['tau']); sig=1-Q(16,5)*e
    mi=F*Exp(-2*e2*(Q(1,2)+a['kap']))
    s5=sig*((1+e3*a['tau'])*Exp(-2*e3*a['u'])-1-e2*e2*F*y*a['al']*a['al']*that*Ri*Ri)-e3*y*a['X']*a['X']*mi*Ri*Ri
    return [A.v,A.d,UK.v+e,UK.d-Q(1,2)*e,s4,s5]
KI=(0,0,2,2,3); KS=(0,0,3,3,2,3)

def exact_test(seed):
    """leading parts of Lemma 2.1 of explicit.md (in the variables b,kappa,u of [B 4.5]) at random rational arguments, exactly"""
    import random
    r=random.Random(seed); q=lambda: Q(r.randint(-30,30),r.randint(1,12)); S=Ser.k; e=Ser([0,1])
    a={n:S(q()) for n in('rho','y','chi','al','b','kap','u','tau','L1','Lp','B','Bp','J1','I2')}
    G={}; fl={n:S(q()) for n in('chi','al','b','u')}; rd={n:S(q()) for n in('chi','al','b','u')}
    def gr(f,g):
        k=tuple(sorted((f,g)));
        if k not in G: G[k]=S(q())
        return G[k]
    a['gr']=gr; a['fl']=lambda f: fl[f]; a['rd']=lambda f: rd[f]
    out=[]; g=interior(e,a); v=lambda n:a[n].c[0]; rho=v('rho')
    g0=-Q(27,5)-Q(117,5)*rho+Q(181,10)*rho**2
    lead=[v('chi')*v('L1')*v('Lp')-v('Bp'),-12*v('chi')*v('L1'),0,0,-6*v('kap')-12*v('B')+rd['b'].c[0]-g0]
    for i in range(5): out.append(all(x==0 for x in g[i].c[:KI[i]]) and g[i].c[KI[i]]==lead[i])
    p=pressure(e,a); out.append(p.c[0]==0 and p.c[1]==0)
    # S
    t=Q(r.randint(2,9),r.randint(1,7))
    if t==1: t=Q(3,2)
    j=q(); s={n:q() for n in('H1','H2','Hs','Hs2','dh','dhb','Bs','u','al','kap','X','tau')}
    y=-Q(1,4)*t*(1-1/t)**2
    b={n:S(x) for n,x in s.items()}; b.update(T=S(t),Ti=S(1/t),iw=S(1/(1-t)),y=S(y))
    g=surface(e,b,j); z2=Q(1,2)+Q(1,4)*(t+1/t); h=Q(1,2)
    d1=Q(2,3)-j*j/2+Q(3,2)*j*j*z2; d2=-Q(1,4)-Q(3,4)*j*j*(3*z2-1)-Q(3,8)*j*j*(t-1/t)
    # expected: field part minus row, with u=Re(zetabar h)+v, V u=V v+dh/2+H2/2, kappa=(dh+dhb)/2+k
    L=[-2*j, 3*j, h*(s['H1']+s['H2']+s['Hs']+s['Hs2'])+d1,
       (s['dh']+s['H2'])/2+h*(1-t)*s['Bs']-Q(3,4)*(s['H1']+s['H2'])-Q(3,4)*s['Hs']-Q(1,4)*s['Hs2']+d2,
       h*(s['dh']+s['dhb'])+2*y*s['Bs'], s['tau']-2*s['u']-y*s['X']**2]
    for i in range(6): out.append(all(x==0 for x in g[i].c[:KS[i]]) and g[i].c[KS[i]]==L[i])
    return out
if __name__=="__main__":
    for s in range(6): r=exact_test(s); print("Lemma 2.1, exact, random arguments",s,": 5 interior rows, pressure, 6 surface rows",all(r),r)
