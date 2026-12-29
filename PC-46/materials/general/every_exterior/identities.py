"""Floating-point checks of four formulas of every_exterior.md, Section 5. Standard library only.
1: (5.2), jumps of V_F and bar V_F on the interface from a_F, b_F.   2: (5.6), the moment P(T).
3: Lemma 5.8, radial gauge for K^A with a density that has a kink on the interface.   4: Section 5.8, the 2x2 determinant is m D_m."""
from cmath import exp,log,pi
from math import sin,cos,sqrt,hypot
import random
random.seed(1); r1=.4694946631; R1=r1*r1
# symmetric functions of (rho,w) as sums c rho^p (w^m+w^-m); derivatives are exact
def ev(c,rho,w,d=(0,0)): return sum(k*p**d[0]*rho**p*(m**d[1]*w**m+(-m)**d[1]*w**-m) for k,p,m in c)
D=[(random.uniform(-1,1),p,m) for p in range(4) for m in range(4)]
rI=lambda w:R1*exp(.03*(w+1/w)+.01j*0); dl=lambda w:.03*(w-1/w)      # ln rho_I and w d/dw of it
e1=0
for _ in range(20):
    w=random.uniform(1,6)*exp(1j*random.uniform(-pi,pi)); rho=rI(w); th=dl(w)/(1-dl(w))       # theta = T d/dT ln rho_I, T=w/rho
    rd=ev(D,rho,w,(1,0)); wd=ev(D,rho,w,(0,1))            # rho d_rho at fixed w ; w d_w at fixed rho
    b=2*rd; V=rd-wd; Vb=rd+wd                            # r d_r F ; V_F ; bar V_F (T = w/rho)
    dw=1e-5; A=lambda w:ev(D,rI(w),w); da=(A(w*(1+dw))-A(w*(1-dw)))/(2*dw)/(1-dl(w))           # T d/dT a_F along the interface
    e1=max(e1,abs(V-((1+2*th)*b-2*da)/(2*(1+th))),abs(Vb-(b+2*da)/(2*(1+th))))
print('1: max error %.1e'%e1)
# 2: chi one-sided in T
c=[(random.uniform(-1,1),p,m) for p in range(3) for m in range(1,4)]
f=lambda r,T:sum(k*r**p*T**m for k,p,m in c); v=lambda r,T:sum(k*(p-2*m)*r**p*T**m for k,p,m in c)   # V = rho d_rho - 2 T d_T
def rT(T): 
    r=R1
    for _ in range(60): r=rI(T*r)
    return r
def quad(g,a,b,n=2000):   # substitution rho = a + (b-a) t^2 removes the half-integer power at 0
    h=1/n; G=lambda t:g(a+(b-a)*t*t)*2*t*(b-a)
    return h/3*(G(0)+G(1)+4*sum(G((2*i+1)*h) for i in range(n//2))+2*sum(G(2*i*h) for i in range(1,n//2)))
P=lambda T:quad(lambda r:r**1.5*f(r,T) if r else 0,0,rT(T)); e2=0
for T in (3+1j,5*exp(2j),4*exp(-1j)):
    h=1e-4; r=rT(T); lhs=2.5*P(T)+2*(P(T*(1+h))-P(T*(1-h)))/(2*h); th=(log(rT(T*(1+h)))-log(rT(T*(1-h))))/(2*h)
    e2=max(e2,abs(lhs-((1+2*th)*r**2.5*f(r,T)-quad(lambda x:x**1.5*v(x,T) if x else 0,0,r))))
print('2: max error %.1e'%e2)
# 3: K = -g (z dvarpi - varpi dz), g(x)=int_0^1 f(tx) t dt; curl must be f; g is C^1, second derivatives jump only on the interface
den=lambda p,z:p*(1+z*z)*(R1-(p*p+z*z))*(5 if p*p+z*z<R1 else 1)
def g(p,z,n=4000):
    k=min(1,r1/hypot(p,z)); s=0
    for a,b in ((0,k),(k,1)):
        if b>a: h=(b-a)/n; F=lambda t:den(t*p,t*z)*t; s+=h/3*(F(a)+F(b)+4*sum(F(a+(2*i+1)*h) for i in range(n//2))+2*sum(F(a+2*i*h) for i in range(1,n//2)))
    return s
e3=0; h=1e-3
for p,z in ((.2,.3),(.5,.4),(.6,r1),(.3,-.7)):
    e3=max(e3,abs((p+0)*(g(p+h,z,400)-g(p-h,z,400))/(2*h)+z*(g(p,z+h,400)-g(p,z-h,400))/(2*h)+2*g(p,z,400)-den(p,z)))
print('3: max error of d(K)=f %.1e'%e3)
I2=lambda p,z,n=4000:(lambda F,h:h/3*(F(0)+F(p)+4*sum(F((2*i+1)*h) for i in range(n//2))+2*sum(F(2*i*h) for i in range(1,n//2))))(lambda q:den(q,z),p/n)
d2=lambda F,z,h=.01:(F(.6,z+h)-2*F(.6,z)+F(.6,z-h))/h**2
print('   second z-derivative at varpi=0.6 just below and above z=r_1: gauge int f dvarpi dz: %.3f %.3f ; radial gauge: %.3f %.3f'%(d2(I2,r1-.011),d2(I2,r1+.011),d2(g,r1-.011),d2(g,r1+.011)))
# 4
e4=0
for m in range(1,6):
    A,Ag,I,Ig,l=[random.uniform(.5,2) for _ in range(5)]
    e4=max(e4,abs((m*Ag)*(-m*I)-(-l*(m+1)*Ig)*(m/l*A)-m*((m+1)*Ig*A-m*I*Ag)))
print('4: max error %.1e'%e4)
