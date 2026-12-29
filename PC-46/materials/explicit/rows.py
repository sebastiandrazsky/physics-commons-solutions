# The exact rows without their second order part, as straight-line programs in abstract arithmetic.
# The same code is run (a) with numbers (test of the orders in e) and (b) with majorants (Section 9 of explicit.md). second_rows.py contains a second version of the rows..
from fractions import Fraction as Q
class Num:            # plain numbers (mpmath)
    def __init__(s,mp): s.mp=mp
    def c(s,x): return s.mp.mpf(x.numerator)/x.denominator if isinstance(x,Q) else s.mp.mpf(x)
    def exp(s,x): return s.mp.exp(x)
    def inv(s,x): return 1/x
    def sqrt(s,x): return s.mp.sqrt(x)
    def ln(s,x): return s.mp.log(x)
class MajOps:         # majorants: every quantity is replaced by the sum of the absolute values of its power series
    def __init__(s,arb): s.arb=arb
    def c(s,x): return M(s.arb(abs(x.numerator))/x.denominator if isinstance(x,Q) else s.arb(abs(x)))
    def _z(s,x):      # x = 1 + (series without constant term)
        z=x.v-1; assert z>=0 and z<s.arb("0.5"),("size",x.v); return z
    def exp(s,x): return M(x.v.exp())
    def inv(s,x): return M(1/(1-s._z(x)))
    def sqrt(s,x): return M(2-(1-s._z(x)).sqrt())
    def ln(s,x): return M(-(1-s._z(x)).log())
class M:
    def __init__(s,v): s.v=v
    def _o(s,o): return o.v if isinstance(o,M) else abs(o)
    def __add__(s,o): return M(s.v+s._o(o))
    __radd__=__add__; __sub__=__add__; __rsub__=__add__
    def __mul__(s,o): return M(s.v*s._o(o))
    __rmul__=__mul__
    def __neg__(s): return s
    def __pow__(s,k): return M(s.v**k)

def interior(O,a):
    """a: dict of arguments. returns e^k_i (F_i - second order part), k=(0,0,2,2,3)"""
    c=O.c; e=a['e']; rho,y=a['rho'],a['y']; chi,al,b,kap,u,tau=[a[k] for k in('chi','al','b','kap','u','tau')]
    L1,Lp,B,Bp,J1,I2=[a[k] for k in('L1','Lp','B','Bp','J1','I2')]; gr=a['gr'];fl=a['fl'];rd=a['rd']
    # gr(f,g)=grad f.grad g ; fl(f)=f^flat ; rd(f)=r d_r f
    one=c(1); e2=e*e; e3=e2*e; e4=e2*e2
    sg=one-c(Q(16,5))*e; sg12=O.sqrt(sg)
    that=O.exp(-(c(2)*e))*(one+e3*tau); q2=that+c(2)*e2*B; q=O.sqrt(q2); qi=O.inv(q)
    I1=O.sqrt(that)+e2*J1
    U0=c(Q(1,2))*rho-c(Q(3,2)); U1=c(Q(9,10))*rho-c(Q(9,20))*rho*rho-c(Q(9,20)); U0p=c(Q(1,2)); U1p=c(Q(9,10))-c(Q(9,10))*rho
    b1=c(Q(3,4))*rho-c(Q(1,4))*rho*rho; b1p=c(Q(3,4))-c(Q(1,2))*rho
    U=e*U0+e2*U1+e3*u; R=one+e2*(b1+b); Ri=O.inv(R); Ri2=Ri*Ri; k=e2*(b1+kap)
    F=O.exp(c(2)*U); Fi=O.exp(-(c(2)*U)); m=O.exp(c(2)*k)*Fi
    # derivative of a function P(rho)+f : gradient products use grad rho.grad f = 2 r d_r f, |grad rho|^2=4 rho, rho^flat=2
    def grp(P1,f1,s1,P2,f2,s2): # grad(P1+s1 f1).grad(P2+s2 f2)
        r=P1*P2*c(4)*rho
        if f2: r=r+P1*s2*c(2)*rd(f2)
        if f1: r=r+P2*s1*c(2)*rd(f1)
        if f1 and f2: r=r+s1*s2*gr(f1,f2)
        return r
    zero=c(0); Up=e*U0p+e2*U1p
    lnRf=Ri*e2*(c(2)*b1p+fl('b'))                       # (ln R)^flat
    glnR=lambda P,f,s: Ri*grp(e2*b1p,'b',e2,P,f,s)       # grad ln R . grad(P+s f)
    att=Fi-e4*F*y*al*al*Ri2                              # -G^tt
    fr=F*Ri2
    # 8 pi <w,w>, 128 pi^2 <W,W>/y
    ww8=-(c(6)*e*sg*q2*att)-c(12)*e4*fr*al*sg12*q*y*chi*L1+c(6)*e3*fr*y*chi*chi*L1*L1
    WWy=-(c(72)*e4*sg*att*y*chi*chi*I1*I1)-c(144)*e4*e3*fr*al*sg12*y*y*chi**3*I1*I2+c(72)*e4*e2*fr*y*y*chi**4*I2*I2
    wwp=-(att*sg*Bp)-e*sg12*fr*al*(q*Lp+e2*y*chi*L1*Bp*qi)+fr*chi*L1*Lp           # <w,w'>/c_0
    wW16=-(c(12)*e*sg*att*q*chi*I1)-c(12)*e4*sg12*fr*al*y*chi*chi*(q*I2+L1*I1)+c(12)*e3*fr*y*chi**3*L1*I2
    G1=-(glnR(zero,'chi',one))-c(2)*chi*lnRf+m*R*R*wwp-m*wW16
    gfl=c(4)*(c(2)*Up+e3*fl('u'))-lnRf
    G2=c(4)*grp(zero,'al',one,Up,'u',e3)-glnR(zero,'al',one)+c(2)*al*gfl+m*Fi*(-(c(12)*sg12*q*chi*L1)+c(12)*e*sg*q2*al
        +y*chi*I1*Ri2*(c(144)*e3*sg12*chi*chi*I2-c(144)*e4*sg*al*chi*I1))
    G3=e2*(c(6)-c(6)*rho)+m*R*(ww8+c(6)*e*sg)-m*Ri*WWy
    om=e4*Ri2*(y*gr('al','al')+c(4)*y*al*fl('al')+c(4)*al*al)       # |grad omega|^2/Y^2
    mFS=O.exp(c(2)*k)*(c(6)*e*sg*q2*Fi*Fi-c(3)*e*sg*Fi-c(72)*e4*sg*y*chi*chi*I1*I1*Ri2*Fi*Fi)
    gUU=grp(Up,'u',e3,Up,'u',e3)
    ps=c(6)*e3*Ri2*(y*gr('chi','chi')+c(4)*y*chi*fl('chi')+c(4)*chi*chi)
    G4=e2*(c(6)-c(8)*rho)-c(2)*mFS+c(Q(1,2))*F*F*om+c(2)*gUU+ps-m*ww8+c(3)*m*Ri2*WWy
    G5=c(3)*e+e2*(c(Q(27,5))-c(9)*rho)+glnR(Up,'u',e3)+c(Q(1,2))*F*F*om-mFS
    return [G1,G2,G3,G4,G5]
KI=(0,0,2,2,3)
def interior0(O,a):
    c=O.c; rho=a['rho']
    g0=-c(Q(27,5))-c(Q(117,5))*rho+c(Q(181,10))*rho*rho
    return [a['chi']*a['L1']*a['Lp']-a['Bp'],-(c(12)*a['chi']*a['L1']),c(0),c(0),-(c(6)*a['kap'])-c(12)*a['B']+a['rd']('b')-g0]

def surface(O,a,j):
    """rows on S: e^k (row - field): (S2),(S2'),(S3),(S3'),(S4),(S5); k=(0,0,3,3,2,3)"""
    c=O.c; e=a['e']; T,Ti=a['T'],a['Ti']; one=c(1); e2=e*e; e3=e2*e; J=c(j)
    p1=a['H1']+a['Hs']; p2=a['H2']+a['Hs2']; d1=a['dh']+(one-T)*a['Bs']; d2=a['dhb']+(one-Ti)*a['Bs']
    f1=one+e2*(c(Q(3,4))+c(Q(1,4))*T+p1); f2=one+e2*(c(Q(3,4))+c(Q(1,4))*Ti+p2)      # f(z)/z, f(zb)/zb
    fp1=one+e2*(c(Q(3,4))-c(Q(1,4))*T+d1); fp2=one+e2*(c(Q(3,4))-c(Q(1,4))*Ti+d2)    # f'(z), f'(zb)
    iw=a['iw']                                                                          # 1/(1-T)
    Rm=(c(Q(3,4))+c(Q(1,4))*Ti+p2)+(c(Q(1,4))*(T-Ti)+p1-p2)*iw; Rf=one+e2*Rm           # (Im f)/varpi
    VRf=e2*((c(Q(3,4))-c(Q(1,4))*T+d1)-Rm)*iw
    c2=e2*(one-J*J); Qq=f1*f2; z2=c(Q(1,4))*(f1*f1*Ti+c(2)*f1*f2+T*f2*f2)
    VQ=fp1*f2; Vz2=c(Q(1,2))*fp1*(f1*Ti+f2)
    D=(Qq+c2)*(Qq+c2)-c(4)*c2*z2; sD=O.sqrt(D); VD=c(2)*(Qq+c2)*VQ-c(4)*c2*Vz2; VsD=c(Q(1,2))*VD*O.inv(sD)
    X2=c(Q(1,2))*(Qq+c2+sD); VX2=c(Q(1,2))*(VQ+VsD); X=O.sqrt(X2); VX=c(Q(1,2))*VX2*O.inv(X)
    a2=J*J*e2; iX2=O.inv(X2); ys=z2*iX2; Vys=Vz2*iX2-z2*iX2*iX2*VX2
    N1=X2-e2+a2*ys; VN1=VX2+a2*Vys; N2=(X+e)*(X+e)+a2*ys; VN2=c(2)*(X+e)*VX+a2*Vys
    E1=X2-c2; 
    UK=c(Q(1,2))*(O.ln(N1)-O.ln(N2)); VUK=c(Q(1,2))*(VN1*O.inv(N1)-VN2*O.inv(N2))
    iE=O.inv(E1); iN=O.inv(N1); Om=-(c(2)*J*(X+e)*iE*iN)
    VOm=-(c(2)*J*(VX*iE*iN-(X+e)*(VX2*iE*iE*iN+iE*iN*iN*VN1)))
    AK=Rf*Rf*Om; VAK=c(2)*Rf*VRf*Om+Rf*Rf*VOm
    kK=c(Q(1,2))*(O.ln(N1)-O.ln(X2-c2*ys))
    s4=kK+c(Q(1,2))*(O.ln(fp1)+O.ln(fp2))-c(Q(1,2))*e2
    u,al,kap,Xs,tau,y=a['u'],a['al'],a['kap'],a['X'],a['tau'],a['y']; e4=e2*e2
    sg=one-c(Q(16,5))*e; U=-e+e3*u; F=O.exp(c(2)*U); that=O.exp(-(c(2)*e))*(one+e3*tau); Ri=O.inv(Rf)
    mi=F*O.exp(-(c(2)*e2*(c(Q(1,2))+kap)))
    s5=sg*((one+e3*tau)*O.exp(-(c(2)*e3*u))-one-e4*F*y*al*al*that*Ri*Ri)-e3*y*Xs*Xs*mi*Ri*Ri
    return [AK,VAK,UK+e,VUK-c(Q(1,2))*e,s4,s5]
KS=(0,0,3,3,2,3)
def surface0(O,a,j):
    c=O.c; T,Ti=a['T'],a['Ti']; J2=c(j)*c(j); one=c(1)
    p1=a['H1']+a['Hs']; p2=a['H2']+a['Hs2']; d1=a['dh']+(one-T)*a['Bs']; d2=a['dhb']+(one-Ti)*a['Bs']
    z2=c(Q(1,2))+c(Q(1,4))*(T+Ti); h=c(Q(1,2))
    return [-(c(2)*c(j)),c(3)*c(j),h*(p1+p2)+c(Q(2,3))-h*J2+c(Q(3,2))*J2*z2,
            h*d1-c(Q(3,4))*p1-c(Q(1,4))*p2-c(Q(3,4))*J2*(c(3)*z2-one)-c(Q(1,4))-c(Q(3,8))*J2*(T-Ti),
            h*(d1+d2), a['tau']-c(2)*a['u']-a['y']*a['X']*a['X']]

def pressure(O,a):
    """2p/eps_s - e(1-rho), from (2.5),(4.1),(4.2) of the base text; every term is of order e^2 at least"""
    c=O.c; e=a['e']; rho,y=a['rho'],a['y']; chi,al,b,kap,u,tau=[a[k] for k in('chi','al','b','kap','u','tau')]
    L1,B=a['L1'],a['B']; gr=a['gr'];fl=a['fl']; one=c(1); e2=e*e; e3=e2*e; e4=e2*e2
    sg=one-c(Q(16,5))*e; q2=O.exp(-(c(2)*e))*(one+e3*tau)+c(2)*e2*B; q=O.sqrt(q2)
    U=e*(c(Q(1,2))*rho-c(Q(3,2)))+e2*(c(Q(9,10))*rho-c(Q(9,20))*rho*rho-c(Q(9,20)))+e3*u
    bb=c(Q(3,4))*rho-c(Q(1,4))*rho*rho; R=one+e2*(bb+b); Ri=O.inv(R); Ri2=Ri*Ri
    F=O.exp(c(2)*U); Fi=O.exp(-(c(2)*U)); mi=F*O.exp(-(c(2)*e2*(bb+kap))); sgi=O.inv(sg); sgr=O.inv(O.sqrt(sg))
    return q2*Fi-one-e*(one-rho)-e4*F*y*al*al*q2*Ri2+c(2)*e3*sgr*F*al*q*y*chi*L1*Ri2 \
        -e2*sgi*Ri2*(F*y*chi*chi*L1*L1+mi*(y*gr('chi','chi')+c(4)*y*chi*fl('chi')+c(4)*chi*chi))
