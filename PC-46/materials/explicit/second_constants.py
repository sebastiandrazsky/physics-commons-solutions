# Second evaluation of the constants of explicit.md at e_0=10^-100, with its own rows (second_rows.py) and its own bounds for Xi_0. Uses no other program.
# Part A: profile facts (Section 3).  Part B: the rounding constants of Sections 4 to 10, compared with the
# inequalities they come from.  Part C: chain of Sections 4 to 11 and conditions (C1)-(C17), for all a/M in [1/2,1].   usage: second_constants.py
import sys
from flint import arb, acb, ctx, fmpq
import second_rows as mr
from second_rows import Maj, MAXZ
ctx.prec=260
def A(x): return arb(x)
T10=arb(10)
def l10(x): return (arb(x).abs_upper()).log()/T10.log()
def l10lo(x): return arb(x).lower().log()/T10.log()
FAIL=[]; MARG={}
def ck(name,lhs,rhs,strict=True):
    lhs=arb(lhs); rhs=arb(rhs); ok=bool(lhs<rhs) if strict else bool(lhs<=rhs)
    if not ok: FAIL.append(name)
    if rhs>0 and lhs.upper()>0:
        m=float((rhs.lower()/lhs.upper()))
        if name not in MARG or m<MARG[name]: MARG[name]=m
    elif name not in MARG: MARG[name]=float('inf') if ok else -1
    return ok
half=arb(1)/2
# ---------------------------------------------------------------- A. profile
def Phi(b,x,N=90):     # sum (-x)^k/(k!(b)_k), |x|<=11 ; remainder geometric
    s=arb(0) if not isinstance(x,acb) else acb(0); t=s+1
    for k in range(N):
        s=s+t; t=-t*x/((k+1)*(b+k))
    r=2*abs(t).upper(); return s+arb(0,r) if isinstance(s,arb) else s+acb(arb(0,r),arb(0,r))
def j2n(x): return Phi(arb(7)/2,x*x/4)      # j_2 divided by x^2/15
lo,hi=arb("5.763"),arb("5.764"); assert j2n(lo)>0 and j2n(hi)<0
for _ in range(230):
    mid=((lo+hi)/2).mid(); v=j2n(mid)
    if v>0: lo=mid
    elif v<0: hi=mid
    else: break
lam=lo.union(hi)
# first zero: j_2>0 on (0,5.7]; (x^3 j_2)'=x^3 j_1<0 on [5.7,5.8]
N=6000
for i in range(N):
    x=arb("5.7")*(arb(2*i+1)/(2*N)+arb(0,arb(1)/(2*N))); assert j2n(x)>0,i
for i in range(100):
    x=arb("5.7")+arb(2*i+1)/2000+arb(0,arb("0.000501")); assert Phi(arb(5)/2,x*x/4)<0
t=lam**2/4; Lt=lam*lam
p0=Phi(arb(5)/2,t)
KG=100; Gc=[]; c=arb(1)
for k in range(KG):
    Gc.append((1-1/p0) if k==0 else -c/p0); c=-c*t/((k+1)*(arb(5)/2+k))
def tailG(r,p=4):      # bound of sum_{k>=KG}|G_k|(k+4)^p r^k
    f=abs(c/p0).upper()*arb(r)**KG*arb(KG+4)**p; q=t*r/((KG+1)*(KG+arb("2.5")))*(arb(KG+5)/(KG+4))**p
    assert q<half; return (f/(1-q)).upper()
TG=tailG(arb("1.25"))
def G(x,d=0):
    s=x*0
    for k in range(KG-1,d-1,-1):
        f=1
        for i in range(d): f*=(k-i)
        s=s*x+f*Gc[k]
    return s+(arb(0,TG*KG**0) if isinstance(s,arb) else acb(arb(0,TG),arb(0,TG)))
def D1(x): return 2*G(x)+x*G(x,1)          # (rho^2G)'/rho
lo,hi=arb("0.43"),arb("0.435"); assert D1(lo)>0 and D1(hi)<0
for _ in range(200):
    mid=((lo+hi)/2).mid(); v=D1(mid)
    if v>0: lo=mid
    elif v<0: hi=mid
    else: break
rs=lo.union(hi); Mst=rs**2*G(rs)
def m(x): return x*x*G(x)/Mst
def m2(x): return (2*G(x)+4*x*G(x,1)+x*x*G(x,2))/Mst
# (P1)
def P1():
    d=arb("0.05"); X=rs+arb(0,d)
    # |xi|<=0.05: m=1+int int m'' ; m''<=-6
    n=0
    for i in range(20):
        x=rs-d+2*d*(arb(2*i+1)/40)+arb(0,d/20); assert m2(x)<-6; n+=1
    st=[(arb(0),rs-d),(rs+d,arb(1))]
    while st:
        a,b=st.pop(); x=((a+b)/2)+arb(0,((b-a)/2).upper())
        if m(x)<1-3*(x-rs)**2: n+=1; continue
        # near x=1 or if overestimated: split
        assert (b-a)>arb("1e-5"),(a,b); c_=((a+b)/2).mid(); st+= [(a,c_),(c_,b)]
    return n
nP1=P1()
# (P2)
xi=arb("0.06"); cc=arb(0)
for i in range(60):
    x=rs-xi+2*xi*(arb(2*i+1)/120)+arb(0,xi/60); v=abs(m2(x))/2; cc=cc.max(v.upper())
j0t=2*xi*(rs-xi)**(arb(3)/2)*(1-cc*xi*xi/3); i0t=j0t*G(rs+xi)
j0,i0=arb("0.0263"),arb("0.0502"); ck("P2 j0",j0,j0t); ck("P2 i0",i0,i0t); ck("P2 Bernoulli",cc*xi*xi,1)
# (P3)
cD=arb("0.0907"); ph=[Phi(2*n+arb(5)/2,t) for n in range(8)]
ck("P3 phi0",abs(ph[0]+arb("0.08617")),arb("1e-5"))
for n in range(1,8): ck("P3 phi_n",cD,ph[n])
ck("P3 n>=8",cD,1-t/arb("18.5")); ck("P3 0.0861",arb("0.0861"),abs(ph[0])); ck("L3.1 D0",cD,-5*ph[0])
# (P4)
gam=-rs**2*m2(rs); mx=arb(0); N=600
for i in range(N):
    th=2*arb.pi()*(arb(i)+half+arb(0,half))/N; z=rs*(acb(arb("0.2")*th.cos(),arb("0.2")*th.sin())).exp()
    mx=mx.max(abs(z*z*G(z)/Mst-1).upper())
ck("P4",mx,arb("0.1051"))
rho1=arb("1.1")
def SG(f,r=rho1): return sum((abs(Gc[k])*f(k)*r**k for k in range(KG)),arb(0))+arb(0,TG)
CG=SG(lambda k:1); CG1=SG(lambda k:k); ck("P5 C_G",CG,arb("168.8")); ck("P5 C_G'",CG1,arb("355.9"))
G0=G(arb(0)); Grs=G(rs)
def pochs(a,b,x,w=lambda k:1):   # sum w(k) x^k/((a)_k (b)_k)
    s=arb(0); u=arb(1)
    for k in range(120): s+=w(k)*u; u=u*x/((a+k)*(b+k))
    return s+arb(0,(u*400).upper())
# ---------------------------------------------------------------- parameters 4.1
R0=arb(2)*T10**17; rb=arb("0.005"); Z=4*rb**2*R0; r0=T10**-18; rA=T10**-4; ep=T10**4/R0; ck_=ep; l=(1/rb).log()
hA,hb,hB,hu,hX,hBs,hH,w5=T10**4,2*T10**21,3*T10**20,3*T10**21,3*T10**5,arb(10),T10**10,T10**26
nu0=T10**-50; e0=nu0**2; e1=T10**-13
s2=arb(2).sqrt()
T5=arb("1.001")*4*s2*R0; T3=arb("1.001")*2*s2*R0; t5=arb("1.001")*64*s2/R0
ew=arb("1.02")*t5/rb; Yy=(arb("1.01")*T5+rho1)/2; eD=arb("6.1")*ew/rb
cN=arb("1.13")*l+arb("1.1"); cV=arb("2.32")*l+arb("3.5")
SMALL=arb("1.000001")
# ---------------------------------------------------------------- B. rounding constants
ex=(ep*3).exp()
ck("4 |T|5/2",4*s2*R0*ex,T5); ck("4 |T|3/2",2*s2*R0*ex,T3); ck("4 |1/T|5/2",16*4*s2/R0*ex,t5); ck("4 r",(2*ep).exp(),arb("1.001"))
iw_=arb("1.001")*t5/rb; ck("4 1/(w-1)",iw_/(1-iw_),ew)
ck("4 y",(arb("1.003")*T5+2*arb("1.001")+t5)/4,Yy)
ck("4 J-1",((arb("2.5")*ep).exp()*(1+arb("1.2")*ep)-1),5*ep); ck("4 kappa1",(arb("1.2")+2+1)*ep,5*ep)
cl=1/(rs/rb).log(); cr=1/abs(rs.log()); ck("4.3 c",cl.max(cr),arb("1.2")); ck("4 e^nu",(arb("1.5")*ep).exp()-1,arb("1.6")*ep)
ck("4 core y",(Z+rho1)/2,Yy)
def lemma42():
    # solve the raw inequalities: v<=k1 q0+k2(v+b), q0=|V(rb)|+|S|_1, F<=f0+k3 v+k4 b, b<=k5(2F+k6 v); all with Q=1 and split maximised
    k1=(1+2*ep)*(1+2*ep); k2=(1+6*ep)*(1+2*ep)*(6*arb("1.001")*ew/rb)/4; k3=(1+ep)*l; k4=5*ep/rb; k5=1/(1-3*ep); k6=1+ep
    # worst case: q0=1,f0=1 (more than the truth)
    # b=k5(2(1+k3 v+k4 b)+k6 v) -> b=(2k5+k5(2k3+k6)v)/(1-2k5k4)
    B0=2*k5/(1-2*k5*k4); B1=k5*(2*k3+k6)/(1-2*k5*k4)
    v=(k1+k2*B0)/(1-k2*(1+B1)); b=B0+B1*v; F=1+k3*v+k4*b
    ck("4.2 v<=1.1Q",v,arb("1.1")); ck("4.2 c_N",F,cN); ck("4.2 c_V",b,cV)
lemma42()
def lemma43():
    nus=[arb(0),half,arb(1),3*half]; w1=arb(0)
    for nu in nus:
        for mm in range(0,60):
            for i in range(0,60):
                den=4*(i+1)*(2*mm+i+1+nu); g=(rho1+rho1**(-i))/den; dg=rho1*(i+1)/den
                w1=w1.max((dg+mm*g).upper()).max(g.upper())
    # i or m >=60: (rho1+1)/(4(i+1)(..))(1+m)+rho1/(4*60) small
    big=(rho1+1)/8+rho1/240; w1=w1.max(big.upper())
    ck("4.3 0.54",w1,arb("0.54")); cp=12/(Z-rho1)*w1; ck("4.3 1.1",1/(1-cp),arb("1.1"))
lemma43()
x=arb("0.3")   # Lemma 4.4
ck("4.4 r_s/(1/7)",arb(3)/32*7*(3*ep).exp(),1); ck("4.4 R0/4",(2*ep).exp()/4,half)
for mm in range(1,40): ck("4.4 Z^m",2*(1+mm)*(4*Z/R0)**mm,1); ck("4.4 0.71",arb(4)**(-mm)*arb(1+mm)**(3*half),arb("0.71")); ck("4.4 diff",arb("1.01")*mm*arb(4)**(-mm)*arb(1+mm)**(3*half),1)
for mm in range(1,40): ck("4.4 neg",(16/(R0*Z))**mm*arb(1+mm)**(3*half),T10**-20)
for i in range(1,60): ck("4.4 contr",arb(i)*(arb("0.094")/arb("0.142"))**i,1,False); ck("4.4 contr2",arb(i)*arb(2)**-i,1)
ck("4.5 3.6",arb("1.1")*arb("3.2"),arb("3.6"))
# Section 5
ps=-(1-arb("0.1051")).log(); ck("5 psi",ps,arb("0.112"))
q45=sum((arb("0.112")*k*arb(5)**k*arb("0.01")**(k-3) for k in range(3,60)),arb(0)); ck("5 45",q45,45)
q100=sum((arb("0.112")*k*(k-1)*arb(5)**k*arb("0.01")**(k-3) for k in range(3,60)),arb(0)); ck("5 100",q100,100)
_z=rs*acb(arb(0,ep),arb(0,ep)).exp(); _g=G(_z); _g1=_z*G(_z,1)/_g; _g2=(_z*G(_z,1)+_z*_z*G(_z,2))/_g-_g1**2
ck("5 rhoG'/G near",abs(_g1),4); ck("5 (rho d)(rhoG'/G) near",abs(_g2),4)
ck("5 lips 3/8",max(float(k*(3/8)**(k-1)) for k in range(1,50)),1.0000001); ck("5 lips 3/4",max(float(k*.75**(k-1)) for k in range(1,60)),1.7)
ck("5 -2",abs(rs*G(rs,1)/Grs+2),T10**-20)
# Lemma 5.2
mxI=arb(0)
for n in range(1,400): mxI=mxI.max(((arb.pi()/(arb("2.9")*n)).sqrt()*arb(1+n).sqrt()).upper())
ck("5.2 1.48",mxI,arb("1.48"))   # decreasing in n
def I2n(n):  # n (1+n)^(1/2) int_R xi^2(1-2.9xi^2)^(n-1) over |xi|<=0.57
    if n==1: return arb(2).sqrt()*((1-rs)**3+rs**3)/3
    a=arb("2.9"); X=arb("0.5677"); K=200; s=arb(0)
    for i in range(K):
        u=X*(arb(2*i+1)/(2*K)+arb(0,arb(1)/(2*K))); s+=2*u*u*abs(1-a*u*u)**(n-1)*X/K
    return s*n*arb(n+1).sqrt()
mxJ=arb(0)
for n in range(1,40): mxJ=mxJ.max(I2n(n).upper())
# n>=40: (1-2.9u^2)^(n-1)<=exp(-2.9(n-1)u^2): integral <= sqrt(pi)/2 (2.9(n-1))^(-3/2)
mxJ=mxJ.max((arb.pi().sqrt()/2*(arb("2.9")*39)**(-3*half)*40*arb(41).sqrt()).upper()); ck("5.2 0.63",mxJ,arb("0.63"))
# Lemma 7.1, 7.2 rounding: raw solution of a,b in terms of c_chi and v
def lemma72():
    k5=1/(1-3*ep); a1=l*(1+arb("1.6")*ep+arb("2.7")*ep); a2=l*5*ep     # a<=c+a1 v+a2 b ; b<=k5(2a+(1+ep)v)
    den=1-2*k5*a2; ac=1/den; av=(a1+a2*k5*(1+ep))/den; bc=2*k5*ac; bv=k5*(2*av+1+ep)
    ck("7.2 1.1c",ac,arb("1.1")); ck("7.2 k_A",av,arb("1.01")*l+arb("0.1")); ck("7.2 2.3c",bc,arb("2.3")); ck("7.2 k_B",bv,arb("2.03")*l+arb("1.5"))
lemma72()
ck("7.2 0.26",(1+5*ep)/4,arb("0.26"))
ck("7.4 e_B",6*(1+5*ep)*(2*ep).exp()*arb("1.02")*t5,arb("6.3")*t5)
for n in range(0,60): ck("7.4 t/2",(n+1)*t/(2*n+arb("2.5")),t/2*SMALL)
# Section 8 rounding
for i in range(-200,201): ck("8 2",arb(1+abs(i))/abs(1-2*i),2*SMALL)
ck("8 2.05",2/(1-3*2*ep),arb("2.05")); ck("8 2y",1+T3/2+t5,1+T3)
ck("8 0.51",half*(1+t5*4)*SMALL,arb("0.51"))
rF=arb("2.51")*SMALL*(1+5*ep/rb*10); rb_=2*rF/(1-3*ep); ck("8 1.01*2.51",rF,arb("1.01")*arb("2.51")); ck("8 5.3",rb_,arb("5.3"))
ck("8 6g V",(rb_+rF)*half+arb("0.52")*half+rF*0,6); ck("8 6g bV",rb_+T10**-3,6); ck("8 6g S",arb("1.51")*(1+2*arb("1.01")),6); ck("8 6g rho",(rF+rb_+arb("0.51"))*half*arb("1.001"),6)
for mm in range(1,40): ck("8 core",2*arb("2.01")*(1+2*mm)*(4*Z/R0)**mm,1)
ck("8 1/y",4*t5/(1-t5)**2,arb("4.04")*t5); ck("8 X'",arb("4.04")/2/(1-arb("0.01")),arb("2.06"))
ck("8 1.8<=2",arb("1.8"),2)
# Section 10 rounding
E=arb(1).exp()
for i in range(1,200): ck("10 decay+",(1-arb(1)/100)**i,1)
ck("10 9/e",9/E,arb("3.32"))
dm=arb(1)/4
ck("10 7/d",arb("1.001")*(2*arb("3.32")+arb("1.001")*dm),7)
ck("10 kappa'",half*arb("0.52")*dm+half*arb("2.54")*(dm+arb("1.001")*2*arb("3.32")),9)
ck("10 0.52g",half+T10**-6,arb("0.52")); ck("10 2.54",arb("1.01")*arb("2.51"),arb("2.54"))
ck("10 6.65",arb("1.001")*2*arb("3.32"),arb("6.65")); 
# (V bar V bar chi)*delta <= 6.65 C_M + 0.26(C_L/4+3.5)+1.6/4 C_M
ck("10 0.26",arb("1.003")*arb("1.001")/4,arb("0.26")); ck("10 1.6",arb("1.003")*3*half*(1+2*ew),arb("1.6")); 
ck("10 8C_M",arb("6.65")+arb("0.4")+arb("0.92")*T10**-8,8); ck("10 0.1C_L",arb("0.26")/4,arb("0.1"))
f52=(arb(1)/36).exp()*(arb("22.5")/E)**(5*half); ck("10 202.7",f52,arb("202.7"))
ck("10 laws 10",(arb(32)/(7*E))**4*(arb(7)/32).exp(),10)
for k in range(0,200): ck("10.2 2.83",arb(k+2)**(3*half)/arb(k+1)/arb(1+k)**4,arb("2.83"))
ck("10.2 3",arb("2.83")*(1+dm/8),3); ck("10.2 0.27",(rho1*0+arb("1.001")**2*(1+t5/rb)**2)/4*(1+2*ep)*arb("1.001"),arb("0.27")); ck("10.2 1/8",half/8+arb("0.27")/5,arb(1)/8)
ck("11 4",1/(E*rho1.log()),4)
# ---------------------------------------------------------------- C. chain
class Af:     # a+b X, a,b>=0
    def __init__(s,a,b=0): s.a=arb(a); s.b=arb(b)
    def __add__(s,o): o=o if isinstance(o,Af) else Af(o); return Af(s.a+o.a,s.b+o.b)
    __radd__=__add__
    def __mul__(s,c): return Af(s.a*c,s.b*c)
    __rmul__=__mul__
    def at(s,X): return s.a+s.b*X
def chain(j,full=False,fac=(1,1)):
    o={}
    AA=5*j/(2*lam); La=AA*Mst/4; c0=La/5; cA=arb("1.02")/(AA*Grs)
    X0=(AA**2*(144*Lt/175-16)).sqrt(); h03=(X0**2-3*j*j)/4
    h01=h03/3-(10*j*j-arb(27)/15-arb(117)/25+arb(181)/70+half)/3
    # second derivation of h01,h03: Re(zb h0)=h01+h03 cos2th=-(1/3)(d_r v0+3j^2 P2+1/2)
    # P2 part: h03*4/3=... from u02=X0^2/3=v02+4/3 h03 , v02=j^2
    if j.rad()==0: ck("2.2 h03",abs(h03-(X0**2/3-j*j)*3/4),T10**-9)
    # P0 part: d_r v00(1)=int r^2(12 lam^2A^2*(2/3)r^2 G+g0)dr ; int G r^4=1/5 -> 1.6 (lam A)^2=10 j^2
    dv=10*j*j-arb(27)/15-arb(117)/25+arb(181)/70; P0=-(dv+half)/3          # = h01-h03/3  (cos2th=(4P2-1)/3)
    if j.rad()==0: ck("2.2 h01",abs(h01-h03/3-P0),T10**-9)
    cndn=lambda n,a,b: ck(n,a,b)
    # (C1),(C2)
    yc=(Z+rho1)/2
    cndn("C1 s",yc*(AA*CG+r0+c0/4)/La,R0/8); cndn("C1 rb",rb,arb("0.0065")); cndn("C1 Z",T10**6,Z); cndn("C1 l",5,l)
    cndn("C2 a",ep,T10**-6); cndn("C2 b",5*ep,rb/1000); cndn("C2 c",eD*l,arb("0.005"))
    x=500/R0; q=2*arb("1.02")**2*t5/rs
    cndn("C3 a",q/gam+45*x*x,x); cndn("C3 b",q+4*x*x,x); cndn("C3 c",x+ck_/2,ep)
    cndn("C4 a",100*ep+2000/R0+60*cA*rA,arb(1)/4); cndn("C4 b",3,gam); cndn("C5",cA*rA,arb("0.01"))
    K3=SG(lambda k:(k+2)**3)*rho1**2/Mst; K2=SG(lambda k:(k+2)**2)*rho1**2/Mst; K1=SG(lambda k:(k+1)**2)*rho1/Mst
    eps2=arb("1.02")*(K3*ep+4*K2*ep+3*t5*K1)+10*r0/(AA*Mst)
    cln=(1/rs**2).max(((rs/rb).log()/(rs-rb))**2); eps3=cln*eps2/2; cndn("C6",eps3,arb("0.1"))
    CN=arb("4.8")/Mst*SG(lambda k:k+3)*rho1**2+3*rA/(AA*Mst); cndn("C7",ck_*(CN+1),arb(1)/16)
    u=2*Yy/(La*R0); s=AA*CG+1
    cs=(3*lam+2*s+2*(lam+1)*s*u+u).max(12*(1+s*u)).max(12*Yy/w5)
    # 7.1
    P1_=pochs(arb(2),arb(7)/2,t*rho1); P1p=pochs(arb(1),arb(7)/2,t*rho1); P0_=pochs(arb(1),arb(5)/2,t*rho1)
    P0p=pochs(arb(1),arb(5)/2,t*rho1,lambda k:k); P11=pochs(arb(2),arb(7)/2,t)
    C0=rho1*(P1_/8+P1p/10)+P11/8*(P0_+P0p)/arb("0.0861"); cndn("C8",12*C0,Z/2); Cc=C0/(1-12*C0/(Z-rho1))
    epc=arb("1.01")*AA*CG1*ep+r0; cX=AA*G0+epc
    kA=arb("1.01")*l+arb("0.1"); kB=arb("2.03")*l+arb("1.5")
    Cp=rb**(-3*half)*(2*t/5).exp(); Cm=t.exp()
    ec=(arb("5.5")*ep*Lt+arb("2.4")*eD)/4+12*t*ep; ecm=ec+2*(arb("1.02")+t)*ep
    # raw check of eps_c: coefficient of c_chi in (1/4)|e0| + (2t/5 or t)|e1|
    ck("7.2 eps_c",(5*ep*Lt*arb("1.1")+arb("1.01")*eD*arb("2.3"))/4+t*ep*5*arb("2.3"),ec)
    covP=(5*ep*Lt*kA+arb("1.01")*eD*(1+kB))/4; e1v=ep*(arb("2.7")+5*kB)
    covv=Cp*(covP+2*t/5*e1v)+Cm*(covP+t*e1v); cndn("C9 a",covv,arb("0.005")); cndn("C9 b",ecm,arb("0.001")); ck("7.2 1.05",(1+2*ep)/(1-covv),arb("1.05"))
    def vof(p1p1,cc_): return arb("1.05")*(Cp*(1+arb("0.26")*p1p1+ec*cc_)+Cm*(arb("0.26")*p1p1+ecm*cc_))
    def vofA(p,cc_): return (p*(arb("0.26")*(Cp+Cm))+cc_*(Cp*ec+Cm*ecm)+Cp)*arb("1.05")
    kE=1/(lam*AA*i0*cD); kBb=(1+1/cD)/j0; Ee=Af(0,kE); Bb=Af(0,kBb)
    pc=Bb+Ee*(2*lam*(AA*CG+r0)); p1=Bb*arb("1.8")+Ee*(arb("3.6")*lam*cX); cchi=(pc+1)*Cc
    v=vofA(p1+1,cchi); a=cchi*arb("1.1")+v*kA; b=cchi*arb("2.3")+v*kB
    eB=arb("6.3")*t5/rb.sqrt(); rb52=arb("0.4")*rb**(5*half)
    SL=a*(12*lam)+Ee*(arb("21.6")*cX)+1; SP=cchi*(12*lam)+Ee*(12*(AA*CG+r0))+1; cal=(SP+1)*arb("1.1")
    n1=(v*arb("2.7")+b*5)*ep
    n2=(a*Lt+p1+1)*(5*ep)+1+(v+b)*eB+Bb*(arb("1.1")*eps3)+Ee*(2*lam*(arb("1.8")*epc+arb("1.1")*cX*eps3)) \
       +(pc+1+Bb+Ee*(2*lam*cX)+cchi*(12/(Z-rho1)))*rb52
    na=SL*(5*ep)+1+(SL+SP+1)*(eB*(arb("3.6")+arb("3.2")*cV))+Ee*(12*(arb("1.8")*epc+arb("1.1")*cX*eps3)) \
       +(Ee*(12*(AA*CG+r0+cX))+1+cal*(12/(Z-rho1)))*rb52
    XX=(n1*4+n2+cchi*(8*rb**(3*half)*ep)+4)*(t/2)+(na+cal*(4*rb**(3*half)*ep)+4)*(lam/12)
    cndn("C10",XX.b,arb("0.9")); X=XX.a/(1-XX.b)
    Ee,Bb,pc,p1,cchi,v,a,b,SL,SP,cal=[q_.at(X) for q_ in(Ee,Bb,pc,p1,cchi,v,a,b,SL,SP,cal)]
    # 8
    hs=arb("2.05")*(1+T3)*arb("7.2"); fk=arb("7.2")*(1+T3)+1; k_=arb("3.2")*cN*(fk+2); kc=arb("1.1")*(fk+2)
    b1=arb("3.6")*La*R0*Bb+Lt*AA*Yy*a; b2=La*R0*Bb/8+Lt*AA*Yy*cchi
    fv=arb("0.51")*hs+w5; Sv=6*(k_+kc)+12*(b1+b2)+arb("7.2")+arb("6.4")*cV+arb("4.4")+2*w5; v1=arb("3.6")*(fv+Sv)
    g=arb(4)/3*((1+T3)*arb("7.2")/2+arb("0.76")*hs+v1+w5); d=arb("1.01")*g+2*fv+2*w5
    cndn("C16 X",r0*hX,X0/100); Xp=arb("2.06")*t5/X0*(2*d+w5)
    lawi=2*(Ee+Bb)+4*r0*u*(a+cchi); Bi=b1+b2+Yy*(a+cchi); J1i=arb("1.1")*Bi+arb("0.01")*d
    lst={'E':Ee,'B':Bb,'chi core':cchi,'v':v,'a':a,'b':b,'alpha':arb("3.2")*cV*(1+SL+SP)/hA,'alpha core':cal/hA,'b*':(6*g+arb("6.4")*cV)/hb,
      'kappa':(6*g+k_)/hb,'kappa core':(6*g+kc)/hb,'kappa S':(6*g+fk)/hb,'u':(6*g+arb("3.2")*cV*(fv+Sv))/hu,'H':6*g/hb,'Bs':arb("7.2")/hBs,'Hs':hs/hH,'X':Xp/hX,'tau':d/hu,
      'laws':lawi,'Blaw':Bi/hB,'J1':J1i/hB}
    Ctot=arb(0)
    for kk in lst: Ctot=Ctot.max(lst[kk])
    # 9: atoms of Xi_0 in the norm with Z1
    Z1=arb("1.02")*T5; ck("9 Z1",(2*ep).exp()*arb("1.001")**2*T5,Z1); y1=(Z1+rho1)/2; ah1,ah3=abs(h01),abs(h03); lA=lam*AA
    fv0=abs(arb(2)/3-j*j/2+3*j*j/4)+2*2*(arb(3)/8*j*j)*Z1; Sv0=12*Lt*AA**2*y1*CG+arb(27)/5+arb(117)/5*rho1+arb(181)/10*rho1**2
    V0=arb("1.1")*(fv0+Sv0)
    val={'chi':AA*CG,'al':12*lA*((rho1+1)/10+CG/Lt)+2*j,'b':ah1+ah3*(2*Z1+rho1),'kap':ah1+3*ah3*Z1,'u':ah1*rho1+ah3*rho1*Z1+V0}
    dv_={'chi':AA*CG1,'al':12*lA*(rho1/10+CG1/Lt),'b':ah3*(2*Z1+rho1),'u':ah1*rho1+2*ah3*rho1*Z1+V0}
    W={'chi':arb(1),'al':hA,'b':hb,'kap':hb,'u':hu}
    tau0=abs(2*(h01+h03+arb(2)/3+j*j)); pB=arb("1.1")*Lt*AA*La*T5+2*hB; ptau=tau0+2*hu
    pv={n:val[n]+2*W[n] for n in val}; pd={n:dv_[n]+2*W[n] for n in dv_}
    PP=2*Z; cndn("C11",arb("2.03")/rb,PP); ck("9.1 path fac",2*arb("1.001")*(1+4*ew)/rb,PP); ck("9.1 core",2*Z/rho1**2,PP)
    cndn("C12 a",8*e1**3*pB,arb("0.01")); cndn("C12 b",4*e1**2*pB,arb("0.05")); cndn("C12 c",e1**3*ptau,arb("0.01"))
    at={'rho':Maj(rho1),'y':Maj(y1)}
    for n in pv: at[n]=Maj(pv[n])
    at.update(tau=Maj(ptau),L1=Maj(lam+2),Lp=Maj(lam+2),B=Maj(pB),Bp=Maj(Lt*AA+2),I2=Maj(lam/2+2),
      J1=Maj(arb("1.2")*pB+2*hB))
    at['gr']=lambda f,h: Maj(PP*2*pd[f]*pd[h]); at['fl']=lambda f: Maj(PP*2*pd[f]); at['rd']=lambda f: Maj(2*pd[f])
    ee=Maj(e1); G_=mr.interior(ee,at); w=[1,1,1,1,w5]
    Ki=[(G_[i].v*e1**(-1-mr.KI[i])/w[i]) for i in range(5)]
    S={'T':Maj(T5),'Ti':Maj(t5),'iw':Maj(arb("1.02")*t5),'H1':Maj(ah1+ah3*t5+2*hb),'H2':Maj(ah1+ah3*T5+2*hb),'dh':Maj(ah1+3*ah3*t5+2*hb),
       'dhb':Maj(ah1+3*ah3*T5+2*hb),'Hs':Maj(2*hH),'Hs2':Maj(2*hH),'Bs':Maj(2*hBs),'X':Maj(X0+2*hX),'y':Maj(Yy),'tau':Maj(ptau),
       'u':Maj(pv['u']),'al':Maj(pv['al']),'kap':Maj(pv['kap'])}
    jj=Maj(abs(j)); Gs=mr.surface(ee,S,jj); wS=[1,1,w5,w5,1,w5]
    Ks=[(Gs[i].v*e1**(-1-mr.KS[i])/wS[i]) for i in range(6)]
    K=arb(0)
    for q_ in Ki+Ks: K=K.max(q_)
    Kp=mr.pressure(ee,at).v/e1**2
    eps=e0*K+r0*cs+nu0*hX
    # 10
    pt=Bb+2*lam*cX*Ee+1; vt=vof(pt,cchi); at_=arb("1.1")*cchi+kA*vt; bt=arb("2.3")*cchi+kB*vt; CL=Lt*at_+pt
    qf=lambda c_,f_,S_: cV*(2*c_+f_+S_)
    alt=qf(cal,1,12*lam*at_+12*cX*Ee+1); bst=qf(arb("2.2"),0,1); kt=qf(kc,fk,1); Bt=La*R0*Bb+(Lt*AA+1)*Yy*at_
    vvt=qf(arb("1.1")*(fv+Sv),fv,6*kt+12*Bt+2*bst+w5)
    CM=Ctot
    for q_ in(at_,bt,vt,alt/hA,(6*g+bst)/hb,(6*g+kt)/hb,(6*g+vvt)/hu,2*(Ee+Bb)+4*r0*u*at_,(arb("1.1")*Bt+arb("0.01")*d)/hB): CM=CM.max(q_)
    CM=CM*fac[0]
    cndn("C15",eps*CM,half)
    CS=204*(8*CM+arb("0.1")*CL)*fac[1]; ck("10 laws in C_S",20*(Ee+Bb),CS); ck("10 core in C_S",2*Ctot,CS); ck("10 204",arb("202.7"),204)
    ck("10 0.91",arb("0.91"),arb("0.92")*T10**-8*CM)
    Bbar=arb("1.1")*Lt*AA*La*T5+1
    fB=((s+1)*(lam+2)**2+Lt*AA+4).max(12*(s+1)*(lam+2)+1).max(12*(Bbar+2*hB)/w5+1).max(Yy*(X0+2*hX)**2/w5+1)
    be0=(3*La*R0+Lt*AA*Yy)*(r0+c0/4); cndn("C14 a",be0,hB); cndn("C14 b",arb("1.1")*be0+arb("0.01")*(r0+c0/4)*hu,hB)
    ck("10.2 |chi| <= s+1",AA*CG+r0+c0/4,s+1); ck("10.2 rad",r0+c0/4,1)
    bst_=((rA*ck_/4).min(r0)/(2**9*CS)).min(c0**2/(2**30*fB*CS**2)).min(c0/(2**10*CS))
    cndn("C16 e0<=e1",e0,e1); cndn("C16 K",e0*K,bst_/2); cndn("C16 X0",nu0*X0,bst_)
    cndn("C16 (11.1)",3+2*ah1+24*ah3+2*r0*hb+8*r0*hH,T10**4)
    ck("10 e0K<=1",e0*K,1)
    Q_=arb(0)
    for q_ in list(pv.values())+[pd[n] for n in pd]+[X0+2*hX,ptau,lam+2,lam/2+2,pB]: Q_=Q_.max(q_)
    cndn("C17 a",e0*Q_**2,T10**-40); cndn("C17 b",4*e0*Kp,arb("0.01"))
    emax=(bst_/2/K).min((bst_/X0)**2)
    o.update(b0=XX.b,X=X,E=Ee,B=Bb,cchi=l10(cchi),v=l10(v),a=l10(a),b=l10(b),SL=l10(SL),Ctot=l10(Ctot),CM=l10(CM),CL=l10(CL),K=l10(K),CS=l10(CS),fB=l10(fB),
       c0=l10lo(c0),bst=l10lo(bst_),Kp=l10(Kp),Q=l10(Q_),eps=l10(eps),emax=l10lo(emax),eps3=l10(eps3),lst=lst,Ki=[l10(q_) for q_ in Ki+Ks],
       raw=dict(fv=fv,Sv=Sv,g=g,d=d,Xp=Xp,cs=cs,u=u,Cc=Cc,C0=C0,vt=vt,at=at_,bt=bt,alt=alt,kt=kt,Bt=Bt,vvt=vvt,CN=CN,Kp=Kp,K=K,CS=CS,CM=CM,Ctot=Ctot,bst=bst_,X0=X0,h01=h01,h03=h03,V0=V0,fB=fB))
    return o
if __name__=="__main__":
    f=lambda x: float(arb(x).mid())
    print("lambda",lam.str(20),"rho*",rs.str(20),"M*",Mst.str(18),"P1 cells",nP1)
    print("j0,i0",j0t.str(8),i0t.str(8),"gamma0",gam.str(12),"P4",mx.str(8),"C_G",CG.str(9),"C_G'",CG1.str(9))
    print("P3",[p.str(6) for p in ph]); print("e^(1/36)(22.5/e)^2.5 =",f52.str(8))
    for jv in("0.5","0.625","1"):
        o=chain(arb(jv).mid()); print("j",jv,{k:round(f(o[k]),4) for k in o if k not in('lst','Ki','raw')})
        print("   rows K_i",[round(f(x),2) for x in o['Ki']])
        print("   list",{k:round(f(l10(x)),2) for k,x in o['lst'].items()})
    for NI in(32,64):
      agg={}
      for i in range(NI):
        jv=half+arb(2*i+1)/(4*NI)+arb(0,arb(1)/(4*NI)); o=chain(jv)
        for k in o:
            if k in('lst','Ki','raw'): continue
            up=f(arb(o[k]).upper()); lo_=f(arb(o[k]).lower())
            agg[k]=min(agg.get(k,9e99),lo_) if k in('c0','bst','emax') else max(agg.get(k,-9e99),up)
      print("worst over",NI,"intervals of [1/2,1]",{k:round(v,4) for k,v in agg.items()})
    print("max z in (C13):",MAXZ[0].str(5))
    print("FAILED:",FAIL)
    print("number of checks",len(MARG)); print("smallest margins rhs/lhs:")
    for k,v in sorted(MARG.items(),key=lambda x:x[1])[:45]: print("  %-24s %.6g"%(k,v))
    C=[k for k in MARG if k.startswith('C')]; print("conditions:",{k:float('%.4g'%MARG[k]) for k in sorted(C,key=lambda s:(int(s[1:].split()[0]),s))})
    for fac in((25,1),(1,100),(1,150)):
        FAIL.clear()
        for i in range(32): chain(half+arb(2*i+1)/128+arb(0,arb(1)/128),fac=fac)
        print("factor on C_M, C_S",fac,"failed:",sorted(set(FAIL)))
