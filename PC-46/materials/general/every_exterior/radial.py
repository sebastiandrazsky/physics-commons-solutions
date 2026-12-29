from math import *
# Two-cell flows, every_exterior.md Section 5: nonlinear radial free-boundary problem and the 2x2 determinants
# by direct ODE solution (RK4), without Green's formula. Floating point, standard library only.
def j1(x): return x/3-x**3/30+x**5/840 if x<1e-2 else sin(x)/x**2-cos(x)/x
def j2(x): return x*x/15-x**4/210 if x<1e-2 else (3/x**2-1)*sin(x)/x-3*cos(x)/x**2
def bis(f,a,b,n=60):
    fa=f(a)
    for _ in range(n):
        c=(a+b)/2; fc=f(c)
        if (fc>0)==(fa>0): a,fa=c,fc
        else: b=c
    return (a+b)/2
def rk(f,a,b,z,n):
    h=(b-a)/n
    for i in range(n):
        r=a+i*h
        k1=f(r,z);k2=f(r+h/2,[p+h/2*q for p,q in zip(z,k1)]);k3=f(r+h/2,[p+h/2*q for p,q in zip(z,k2)]);k4=f(r+h,[p+h*q for p,q in zip(z,k3)])
        z=[p+h/6*(q+2*s+2*t+u) for p,q,s,t,u in zip(z,k1,k2,k3,k4)]
    return z
lo=bis(j2,8.5,9.5); G=lambda r:1-j1(lo*r)/(r*j1(lo)); r1=bis(G,.3,.6); d=lo*j2(lo*r1)/j1(lo)/r1
def flow(x):
    li=x/r1; C=d*j1(x)/(li*j2(x)); k=d*r1/(li*j2(x)); return li,C,(lambda r:C-k*j1(li*r)/r)
def simp(f,a,b,n=4000):
    h=(b-a)/n; return h/3*(f(a)+f(b)+4*sum(f(a+(2*i+1)*h) for i in range(n//2))+2*sum(f(a+2*i*h) for i in range(1,n//2)))
def S(x):
    li,C,c=flow(x); return li*simp(lambda r:c(r)*r**4,1e-6,r1)+lo*simp(lambda r:G(r)*r**4,r1,1)
xs=bis(S,4.6,5.75,40); li,C,ci=flow(xs); bi=C*li**2; bo=lo**2; jmp=(bo-bi)/d
print("r1 %.8f x0 %.8f li %.5f bi %.4f bo %.4f"%(r1,xs,li,bi,bo))
def run(li,bi,c0):  # nonlinear free-boundary radial problem
    e=1e-3; k=bi-li**2*c0
    f=lambda r,z:[z[1],bi-li*li*z[0]-4*z[1]/r,li*z[0]*r**4]
    z=[c0+k*e*e/10,k*e/5,0.]; a=.46; z=rk(f,e,a,z,3000)
    g=lambda b:rk(f,a,b,z,20)
    rr=bis(lambda b:g(b)[0],.46,.48,50); z2=g(rr)
    return rk(lambda r,z:[z[1],bo-lo*lo*z[0]-4*z[1]/r,lo*z[0]*r**4],rr,1,[0.,z2[1],z2[2]],3000)
def m(l,b):
    c0=ci(1e-3); c=bis(lambda c:run(l,b,c)[0],c0*1.01,c0*.99,42); z=run(l,b,c); return z[1],2*z[2]
print("base chi'(1), j:",m(li,bi))
h=1e-3; Jl=[(p-q)/2/h for p,q in zip(m(li+h,bi),m(li-h,bi))]; Jb=[(p-q)/2/h for p,q in zip(m(li,bi+h),m(li,bi-h))]
print("nonlinear Jacobian d(chi'(1),j)/d(li,bi):",Jl,Jb,"det",Jl[0]*Jb[1]-Jl[1]*Jb[0])
def lin(l,Ri,Ai):
    q=(l-1)*(l+2)
    def sol(p0,on):
        e=.02
        f=lambda r,z:[z[1],on*Ri(r)-li*li*z[0]+q*z[0]/r**2-4*z[1]/r,(li*z[0]+on*Ai(r))*r**(l+3)]
        g=lambda r,z:[z[1],-lo*lo*z[0]+q*z[0]/r**2-4*z[1]/r,lo*z[0]*r**(l+3)]
        u=lambda r:j_l(l,li*r)/r
        z0=[p0*u(e),p0*(u(e+1e-5)-u(e-1e-5))/2e-5,0.] if p0 else [0.,0.,0.]
        z=rk(f,e,r1,z0,4000); return rk(g,r1,1,[z[0],z[1]+jmp*z[0],z[2]],4000)
    H=sol(1,0); p=sol(0,1); t=-p[0]/H[0]; return [p[1]+t*H[1],12*(p[2]+t*H[2])]
def j_l(l,x):
    s=0.;t=1.
    for k in range(1,l+1): t*=x/(2*k+1)
    k=0
    while abs(t)>1e-18*abs(s) or k<3: s+=t; k+=1; t*=-x*x/(2*k*(2*k+2*l+1))
    return s
for mm in range(1,7):
    l=2*mm-1
    cb=lin(l,lambda r:mm*ci(r)**(mm-1)*r**(2*mm-2),lambda r:0.)
    cl=lin(l,lambda r:-li*(mm+1)*ci(r)**mm*r**(2*mm-2),lambda r:ci(r)**mm*r**(2*mm-2))
    print("l",l,"det/(norms) %.4g"%((cb[0]*cl[1]-cb[1]*cl[0])/hypot(*cb)/hypot(*cl)))
