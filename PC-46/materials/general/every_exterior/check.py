"""Floating-point tests for every_exterior.md. Standard library only.  python3 check.py > check.out"""
from math import *
from cells import j1,j2,zero,zeros_j2,simpson
Z=zeros_j2(8)
def rk(f,y,a,b,n):
    h=(b-a)/n; r=a; out=[(r,y)]
    for i in range(n):
        k1=f(r,y);k2=f(r+h/2,[p+h/2*q for p,q in zip(y,k1)]);k3=f(r+h/2,[p+h/2*q for p,q in zip(y,k2)]);k4=f(r+h,[p+h*q for p,q in zip(y,k3)])
        y=[p+h/6*(q+2*s+2*t+u) for p,q,s,t,u in zip(y,k1,k2,k3,k4)]; r=a+(i+1)*h; out.append((r,y))
    return out
def simp(v,h): return h/3*(v[0]+v[-1]+4*sum(v[1::2])+2*sum(v[2:-1:2]))
print("A. D_m/(I_m J_m) by another method (Simpson), one common law lambda_n")
def modes(l,cells,m,N=2000):
    # cells: list of (r_a,r_b,ell_c,chi_c); returns per cell the integrals; f,e as in Section 6
    out=[]; y=[1.,0.,0.,0.]; first=True
    for ra,rb,ell,chi,jump in cells:
        a=ra
        def rhs(r,y):
            c=(2*l+2)/r if r>0 else 0
            if r==0: return [0,-ell*ell*y[0]/(2*l+3),0,(ell-ell*ell*y[2])/(2*l+3)]
            return [y[1],-c*y[1]-ell**2*y[0],y[3],-c*y[3]-ell**2*y[2]+ell]
        y=[y[0],y[1]+jump*y[0],y[2],y[3]+jump*y[2]]
        if ra==0:   # first cell: power series, f=sum (-ell^2 r^2/4)^k/(k!(l+3/2)_k), e=(1-f)/ell
            s=[]
            for i in range(N+1):
                r=rb*i/N; t=-(ell*r)**2/4; term=1.; f=1.; f1=0.
                for k in range(1,120):
                    term*=t/(k*(l+.5+k)); f+=term; f1+=2*k*term
                s.append((r,[f,f1/r if r else 0.,(1-f)/ell,-f1/r/ell if r else 0.]))
        else: s=rk(rhs,y,ra,rb,N)
        y=s[-1][1]; h=(rb-ra)/N
        M=[r**4*chi(r) for r,_ in s]
        P=[M[i]**m for i in range(N+1)]; Q=[M[i]**(m-1)*s[i][0]**4 for i in range(N+1)]
        out.append(dict(ell=ell,I=simp(P,h),J=simp(Q,h),If=simp([p*v[1][0] for p,v in zip(P,s)],h),Jf=simp([p*v[1][0] for p,v in zip(Q,s)],h),
          Ie=simp([p*v[1][2] for p,v in zip(P,s)],h),Je=simp([p*v[1][2] for p,v in zip(Q,s)],h)))
    return out,y[0]
def minor(c,m): # columns b,l of one cell
    return c['Jf']*(-c['ell']*(m+1)*c['Ie']+c['I'])+c['ell']*(m+1)*c['If']*c['Je']
for n in (1,2,3,6):
    l=Z[n-1]; G=lambda r:1-(j1(l*r)/r if r>1e-9 else l/3)/j1(l)
    row=[]
    for m in (2,3,4,10,40,80):
        o,f1=modes(2*m-1,[(0.,1.,l,G,0.)],m); c=o[0]
        row.append("%d:%.5f"%(m,((m+1)*c['If']*c['J']-m*c['I']*c['Jf'])/(c['I']*c['J'])))
    print(" n=%d "%n," ".join(row))
print("B. integrals of Lemma E1: n, int G r^6 - (1/7-2/lambda^2)")
for l in Z: print("  %.6f %.1e"%(l,simpson(lambda r:(1-(j1(l*r)/r if r>1e-9 else l/3)/j1(l))*r**6,0,1)-1/7+2/l**2))
k8=25/7-50/Z[7]**2
print("C. Tomimatsu-Sato delta=2 covered for |J|/M^2 > %.5f (kappa_8=%.6f)"%((4*k8-3)**-.5,k8))
print("D. two-cell flow with zero angular momentum (Section 4), solvability of the low modes")
l=Z[1]; Gf=lambda r:1-j1(l*r)/r/j1(l); r1=zero(Gf,.3,.9); d=l*j2(l*r1)/r1/j1(l); Jo=simpson(lambda r:Gf(r)*r**4,r1,1)
def flow(x):
    l1=x/r1; C=d*j1(x)/(l1*j2(x)); return l1,C,(lambda r:C-d*r1/l1/j2(x)*(j1(l1*r)/r if r>1e-9 else l1/3))
x0=zero(lambda x:(lambda t:t[0]*simpson(lambda r:t[2](r)*r**4,0,r1)+l*Jo)(flow(x)),4.4934,5.75)
l1,C,chi=flow(x0); beta=l*l-C*l1*l1
Mi=max(abs(r1*k/2000)**4*abs(chi(r1*k/2000)) for k in range(1,2001)); Mo=max((r1+(1-r1)*k/2000)**4*abs(Gf(r1+(1-r1)*k/2000)) for k in range(2001))
print("  x0=%.6f l1=%.6f jump of chi''=%.3f max|M| inner %.4f outer %.4f"%(x0,l1,beta,Mi,Mo))
print("  m: value f(1); minors/(IJ) for the laws of the inner and of the outer cell")
for m in (1,2,3,4,5,6,8,12,20,40):
    o,f1=modes(2*m-1,[(0.,r1,l1,chi,0.),(r1,1.,l,Gf,beta/d)],m)
    print("  %d: %.4f  %.5f %.5f"%(m,f1,minor(o[0],m)/abs(o[0]['I']*o[0]['J']),minor(o[1],m)/abs(o[1]['I']*o[1]['J'])))
print("E. interface term in the linearised equation: the family with outer constant ell (r_1 moves), ell_i fixed.")
y1=lambda x:-cos(x)/x**2-sin(x)/x
y2=lambda x:(1/x-3/x**3)*cos(x)-3*sin(x)/x**2
def fam(l,li):
    psi=lambda r:l*l/r*(j2(l)*y1(l*r)-y2(l)*j1(l*r)); co=lambda r:1-psi(r)
    r1=zero(co,.35,.6); dd=(co(r1+1e-5)-co(r1-1e-5))/2e-5; x=li*r1; C=dd*j1(x)/(li*j2(x))
    return r1,dd,C,co,(lambda r:C-dd*r1/li/j2(x)*(j1(li*r)/r if r>1e-9 else li/3))
li=l1; h=1e-4; f0=fam(l,li); fp=fam(l+h,li); fm=fam(l-h,li); r1,dd,C=f0[:3]
dbo=2*l; dbi=(fp[2]-fm[2])/(2*h)*li**2
for name,jump in (("with",(l*l-C*li*li)/dd),("without (control)",0.)):
    N=4000; ph=lambda r:j1(li*r)/r if r>1e-9 else li/3
    y=[ph(r1),-li*j2(li*r1)/r1]; y[1]+=jump*y[0]
    sol=rk(lambda r,y:[y[1],-4/r*y[1]-l*l*y[0]],y,r1,1.,N); hh=(1-r1)/N
    a=simpson(lambda r:dbi*ph(r)*r**4,0,r1); b=simp([(dbo-2*l*f0[3](r))*y[0]*r**4 for r,y in sol],hh)
    print("  %s jump: inner %.6f outer %.6f sum %.2e (must be 0)"%(name,a,b,a+b))
