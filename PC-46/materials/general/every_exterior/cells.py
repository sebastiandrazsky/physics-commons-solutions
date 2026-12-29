"""Leading-order flows with spherical cells (every_exterior.md, Sections 2 and 4). Floating point, standard library only.
chi radial and C^1; in cell i: chi''+4chi'/r+l_i^2 chi=b_i, L=sigma_i l_i s, B=b_i s.
j=2*int sigma_i l_i chi r^4 dr,  Q=4*int b_i chi r^6 dr,  X_0^2=2(Q-q)."""
from math import sin,cos,sqrt,pi
j1=lambda x: sin(x)/x**2-cos(x)/x if x>1e-2 else x/3-x**3/30
j2=lambda x: (3/x**3-1/x)*sin(x)-3*cos(x)/x**2 if x>5e-2 else x*x/15-x**4/210
def zero(f,a,b):
    fa=f(a)
    for _ in range(200):
        m=(a+b)/2
        if (f(m)>0)==(fa>0): a=m
        else: b=m
    return (a+b)/2
def zeros_j2(n):
    z=[];x=4.0
    while len(z)<n:
        if j2(x)*j2(x+.05)<0: z.append(zero(j2,x,x+.05))
        x+=.05
    return z
def simpson(f,a,b,n=4000):
    h=(b-a)/n
    return h/3*(f(a)+f(b)+4*sum(f(a+(2*i+1)*h) for i in range(n//2))+2*sum(f(a+2*i*h) for i in range(1,n//2)))
if __name__=="__main__":
    Z=zeros_j2(8)
    print("n lambda_n kappa_n=25/7-50/lambda^2 | cell integrals of G r^4 (sum 1/5) | kappa for the best choice of swirl signs")
    from itertools import product
    for n,l in enumerate(Z,1):
        G=lambda r:1-(j1(l*r)/r if r>1e-9 else l/3)/j1(l)
        N=6000; rr=[i/N for i in range(1,N)]
        c=[0.]+[zero(G,a,b) for a,b in zip(rr,rr[1:]) if G(a)*G(b)<0 and b<1-1e-3]+[1.]
        g=[simpson(lambda r:G(r)*r**4,a,b) for a,b in zip(c,c[1:])]
        I4=1/7-2/l**2
        assert abs(sum(g)-.2)<1e-8
        best=min(((abs(sum(s*x for s,x in zip(sg,g))),sg) for sg in product((1,-1),repeat=len(g)) if sg[0]==1))
        print(n,"%.6f %.6f"%(l,25*I4),["%.4f"%x for x in g],"S=%.5f kappa=%.3f"%(best[0],I4/best[0]**2),best[1])
    # two cells: outer cell of G_2, inner cell with its own constant l1, swirl reversed
    l=Z[1]; G=lambda r:1-j1(l*r)/r/j1(l); r1=zero(G,.3,.9)
    d=l*j2(l*r1)/r1/j1(l)              # chi'(r1)
    Jo=simpson(lambda r:G(r)*r**4,r1,1); Qo=4*l*l*simpson(lambda r:G(r)*r**6,r1,1)
    def inner(x):
        l1=x/r1; C=d*j1(x)/(l1*j2(x))
        chi=lambda r:C-d*r1/l1/j2(x)*(j1(l1*r)/r if r>1e-9 else l1/3)
        return l1,C,simpson(lambda r:chi(r)*r**4,0,r1),4*C*l1*l1*simpson(lambda r:chi(r)*r**6,0,r1)
    print("r1=%.6f chi'(r1)=%.6f outer: l*int=%.6f Q_o=%.6f"%(r1,d,l*Jo,Qo))
    S=lambda x:(lambda t:2*(t[0]*t[2]*(1)+l*Jo))(inner(x))   # sigma: L=+l1 s inside (s<0), +l s outside
    print("x=l1*r1  l1  j(same sign)  j(reversed)  Q  Q/j_same^2 Q/j_rev^2")
    for x in (.5,1,2,3,4,4.4934,5,5.3,5.5,l*r1,5.7):
        l1,C,Ji,Qi=inner(x); a=2*(l1*Ji+l*Jo); b=2*(-l1*Ji+l*Jo); Q=Qi+Qo
        print("%.4f %.4f %.5f %.5f %.5f %.4f %.4f"%(x,l1,a,b,Q,Q/a/a,Q/b/b))
    x0=zero(S,.5,5.7); l1,C,Ji,Qi=inner(x0)
    print("zero angular momentum: x=%.10f l1=%.8f C=%.8f Q=%.8f"%(x0,l1,C,Qi+Qo))
