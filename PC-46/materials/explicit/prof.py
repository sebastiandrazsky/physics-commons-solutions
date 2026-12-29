# Ball arithmetic facts on the profile G, M, m (Section 3 of explicit.md). All printed numbers are rigorous bounds.
from flint import arb, acb, ctx, fmpq
import json, sys
ctx.prec = 200
def A(x): return arb(x)
def j2n(x):  # x^3 * j_2(x) up to sign: (3-x^2) sin x - 3 x cos x
    return (3-x*x)*x.sin()-3*x*x.cos()
# first positive zero of j_2: bisection by sign of balls; no zero in (0,5.7] (checked by subdivision, near 0 by series)
lo,hi=A("5.7"),A("5.8")
assert j2n(lo)*j2n(hi)<0
for _ in range(180):
    mid=((lo+hi)/2).mid(); s=j2n(mid)
    if s*j2n(lo)>0: lo=mid
    elif s*j2n(lo)<0: hi=mid
    else: break
lam=lo.union(hi)
def Phi(b,x,K=80,ab=False): # sum (-x)^k/(k!(b)_k), ab: absolute values
    s=arb(0);t=arb(1)
    for k in range(K):
        s+= t if (ab or k%2==0) else -t
        t=t*x/((k+1)*(b+k))
    q=x.abs_upper()/((K+1)*(b+K)); assert q<A("0.5")
    e=(2*t).abs_upper(); return s+arb(0,e)
# j_2(x) = x^2/15 Phi_{7/2}(x^2/4) > 0 on (0,5.7]: subdivision
def pos(f,a,b,tol=1e-6):   # proves f>0 on [a,b] by bisection
    st=[(a,b)]
    while st:
        a,b=st.pop()
        if f(A(a).union(A(b)))>0: continue
        assert b-a>tol,(a,b); c=(a+b)/2; st+=[(a,c),(c,b)]
    return True
pos(lambda x:Phi(A("3.5"),x*x/4),0.0,1.5); pos(j2n,1.5,5.7)
t=lam*lam/4
half=A("0.5")
# G = 1 - (lam/(3 j1(lam))) Phi_{5/2}(t rho);  j1(lam)= (lam/3) Phi_{5/2}(t)
P52=Phi(A("2.5"),t); g0=1/P52   # G = 1 - Phi_{5/2}(t rho)/Phi_{5/2}(t)
def coeffs(K):
    c=[];u=arb(1)
    for k in range(K):
        c.append(-(u if k%2==0 else -u)*g0); u=u*t/((k+1)*(A("2.5")+k))
    c[0]+=1; return c
KG=70; g=coeffs(KG)
tail=(A(2)*abs(g[-1])*A("1.3")**KG)
# remainder of the series of G, G', G'' for |x|<=1.25: sum_{k>=KG} |g_k| k^2 1.25^k. |g_{k+1}/g_k|=t/((k+1)(k+5/2)), so consecutive terms have a ratio below 1/2
gK=abs(g[-1])*t/(KG*(KG+A("1.5"))); assert A("1.25")*t/((KG+1)*(KG+A("2.5")))*A(KG+1)**2/A(KG)**2<A("0.5")
assert 2*gK*KG**2*A("1.25")**KG<A("1e-120"); REM=arb(0,A("1e-120"))
def Gd(x,d):  # enclosure of the d-th derivative of G in rho, d<=2, |x|<=1.25, works for arb/acb
    assert d<=2 and abs(x).abs_upper()<=A("1.25")
    s=0
    for k in range(KG-1,d-1,-1):
        f=1
        for i in range(d): f*=(k-i)
        s=s*x+g[k]*f
    return s+(acb(REM,REM) if isinstance(x,acb) else REM)
def Cn(rho1,p): # sum |g_k| k^p rho1^k
    return sum((abs(g[k])*(A(k)**p if p else 1)*A(rho1)**k for k in range(KG)),arb(0))+tail*KG**p
Mf=lambda x:x*x*Gd(x,0)
M1=lambda x:2*x*Gd(x,0)+x*x*Gd(x,1)
M2=lambda x:2*Gd(x,0)+4*x*Gd(x,1)+x*x*Gd(x,2)
lo,hi=A("0.4"),A("0.46"); assert M1(lo)>0 and M1(hi)<0
for _ in range(180):
    mid=((lo+hi)/2).mid(); s=M1(mid)
    if s>0: lo=mid
    elif s<0: hi=mid
    else: break
rs=lo.union(hi); Ms=Mf(rs)
if __name__=="__main__":
    print("lambda",lam.str(20)); print("t",t.str(20)); print("rho_*",rs.str(20),"M_*",Ms.str(20))
    print("G(0)",Gd(A(0),0).str(12),"G(rho_*)",Gd(rs,0).str(12),"Phi_{5/2}(1)",P52.str(12))
    # m <= 1-3 xi^2 on [0,1]: |xi|<=0.1: m''<=-6; outside: subdivision
    N=400
    for i in range(N):
        x=rs+A("-0.1").union(A("-0.1")+A("0.2")/N)+A("0.2")*i/N
        assert M2(x)/Ms<-6
    n2=0;stack=[(0.0,0.3324),(0.5323,1.0)]
    while stack:
        a,b=stack.pop(); x=A(a).union(A(b))
        xi=x-rs
        if Mf(x)/Ms+3*xi*xi<1: n2+=1; continue
        assert b-a>1e-7; c=(a+b)/2; stack+=[(a,c),(c,b)]
    print('m<=1-3xi^2 on [0,1]: proved,',n2,"cells")
    # lower bounds for J_n,I_n: on |xi|<=h=0.06/sqrt(n+1), m>=1-c xi^2, c=max|m''|/2 on |xi|<=0.06
    c=0
    for i in range(200):
        x=rs+(A("-0.06")+A("0.12")*i/200).union(A("-0.06")+A("0.12")*(i+1)/200)
        v=(-M2(x)/Ms/2).abs_upper(); c=v if c==0 or v>c else c
    q=1-c*A("0.0036"); xl=rs-A("0.06"); xr=rs+A("0.06")
    j0=A("0.12")*q*xl**A("1.5"); i0=j0*Gd(xr,0)
    assert j0>A("0.0263") and i0>A("0.0502")
    print("c",c.str(6),"j_0>=",j0.str(8),"i_0>=",i0.str(8))
    for r1 in ("1.1",): print("C_G,C_rhoG',C_(rho d)^2G at",r1,Cn(r1,0).str(8),Cn(r1,1).str(8),Cn(r1,2).str(8))
    print("gamma_0=-rho^2 m''",(-rs*rs*M2(rs)/Ms).str(12))
    # psi(l)=ln m(rho_* e^l) on the disc |l|<=0.2: bound of |m-1| and hence of |psi|
    mx=0
    for i in range(400):
        th=acb(0,1)*(A(i)/400).union(A(i+1)/400)*2*arb.pi()
        z=acb(rs)*((A("0.2")*th.exp()).exp()); v=(z*z*Gd(z,0)/Ms-1); v=abs(v).abs_upper()
        mx=v if mx==0 or v>mx else mx
    assert mx<A("0.1051")
    print("max |m-1| on |l|=0.2:",mx.str(8))
    # phi_n(1)=Phi_{2n+5/2}(t)
    assert Phi(A("2.5"),t)<A("-0.0861") and all(Phi(A(2*n)+A("2.5"),t)>A("0.0907") for n in range(1,8)) and 1-t/A("18.5")>A("0.0907")
    assert abs(Gd(rs,0)-A("2.54621"))<A("0.00001") and abs((-rs*rs*M2(rs)/Ms)-A("3.18042"))<A("0.00001")
    print("phi_0(1)",Phi(A("2.5"),t).str(10),"phi_n(1), n=1..7",[Phi(A(2*n)+A("2.5"),t).str(6,radius=False) for n in range(1,8)]," n>=8: >=",(1-t/A("18.5")).str(5))
    r1=A("1.1")
    F=lambda a,b:None
    def S2(a,b,p=0): # sum (t r1)^k k^p/((a)_k (b)_k)
        s=arb(0);u=arb(1)
        for k in range(80):
            s+=u*(A(k)**p if p else 1); u=u*t*r1/((a+k)*(b+k))
        return s+arb(0,(u*200).abs_upper())
    print("Phi_1=S(2,7/2)",S2(A(2),A("3.5")).str(8),"Phi_1'=S(1,7/2)",S2(A(1),A("3.5")).str(8),"Phi_0=S(1,5/2)",S2(A(1),A("2.5")).str(8),"Phi_0'",S2(A(1),A("2.5"),1).str(8))
