# Tests for explicit.md, separate from check.py: (4.4); int x^{3/2} phi_0^2 = phi_0(1)^2 (Lemma 3.1); D_n of Lemma 3.1 for n<=3
from fractions import Fraction as Q
from collections import defaultdict
import random
def Lap(F,nu):       # F: dict (a,b)->coef of z^a zb^b, symmetric. Lap = 4 d dbar F + 2 nu * F^flat, F^flat=(2/rho)(w V-Vb)/(w-1), w=zb/z -> 2(zb V/z ... )
    R=defaultdict(Q)
    for (a,b),c in F.items():
        if a and b: R[a-1,b-1]+=4*a*b*c
    # F^flat = -2 (dF/dz - dF/dzb)/(z-zb)  [1/varpi=2i/(z-zb), d_varpi=i(d_z-d_zb)]
    N=defaultdict(Q)
    for (a,b),c in F.items():
        if a: N[a-1,b]+=a*c
        if b: N[a,b-1]-=b*c
    # divide N (antisymmetric) by z-zb, degree by degree
    D=defaultdict(dict)
    for (a,b),c in N.items():
        if c: D[a+b][a]=c
    for d,p in D.items():
        r=Q(0); 
        for a in range(d,0,-1):        # synthetic division in z with root zb
            r=p.get(a,Q(0))+r; 
            if r: R[a-1,d-a]+=2*nu*(-2)*r
        assert r+p.get(0,Q(0))==0
    return {k:v for k,v in R.items() if v}
def mk(g):           # g: {m:[coef of rho^i]}
    F=defaultdict(Q)
    for m,co in g.items():
        for i,c in enumerate(co):
            F[i+2*m,i]+=c
            if m: F[i,i+2*m]+=c
    return F
rn=random.Random(5); ok=True
for nu in(Q(0),Q(1,2),Q(1),Q(3,2)):
    for tr in range(5):
        g={m:[Q(rn.randint(-9,9),rn.randint(1,5)) for i in range(4)] for m in range(4)}
        L=Lap(mk(g),nu); h={m:[Q(0)]*8 for m in g}
        for m in g:
            for i,c in enumerate(g[m]):
                if i: h[m][i-1]+=4*i*(i-1+2*m+1+nu)*c
            for k in g:
                if k>m:
                    for i,c in enumerate(g[k]): h[m][i+k-1-m]-=8*nu*k*c
        R={k:v for k,v in mk(h).items() if v}; ok&=(R==L)
print("(4.4) exact, 20 random fields:",ok)
import second_constants as M
from flint import arb
x=M.t; c=[arb(1)]
for k in range(80): c.append(-c[-1]*x/((k+1)*(arb(5)/2+k)))
s=sum((c[i]*c[k]/(i+k+arb(5)/2) for i in range(80) for k in range(80)),arb(0)); print("int x^1.5 phi0^2 - phi0(1)^2:",(s-M.p0**2).str(5))
def poly_int(p): return sum((a/(k+arb(5)/2) for k,a in enumerate(p)),arb(0))
def mul(p,q,N=170):
    r=[arb(0)]*N
    for i,a in enumerate(p):
        if i<N:
            for k,b in enumerate(q):
                if i+k<N: r[i+k]+=a*b
    return r
g=[a for a in M.Gc[:60]]; m=[arb(0),arb(0)]+[a/M.Mst for a in g]; w=[arb(1)]; out=[]
# D_n for n=0..3 by series (enough digits at 260 bits)
for n in range(0,4):
    b=arb(5)/2+2*n; f=[arb(1)]
    for k in range(50): f.append(-f[-1]*x/((k+1)*(b+k)))
    wG=mul(w,g); a2=poly_int(mul(w,f))/poly_int(w); a1=poly_int(mul(wG,f))/poly_int(wG); out.append(((n+2)*a1-(n+1)*a2).str(6)); w=mul(w,m)
print("D_0..D_3 (must be >=0.0907):",out)
