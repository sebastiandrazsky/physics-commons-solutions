# Extremal branches (Section 5.5): (a) Jacobians of (J_S1,J_S2,Q,D) in (L',three parameters) at sample points, exact rationals;
# (b) two extremal rings with equal (J_S1,J_S2,Q,D) and different mass: Krawczyk test in rational interval arithmetic. Uses data/charges_{A,B,C}.txt.
from exact import *
from fractions import Fraction as Fr
from types import SimpleNamespace as NS
class I:                                             # interval with outward rounding to 2^-220
    __slots__=('a','b')
    def __init__(s,a,b=None):
        a=Fr(a); b=a if b is None else Fr(b); m=1<<220
        s.a=a if a.denominator<=m else Fr((a*m).__floor__(),m); s.b=b if b.denominator<=m else Fr((b*m).__ceil__(),m)
    def _c(o): return o if isinstance(o,I) else I(o)
    def __add__(s,o): o=I._c(o); return I(s.a+o.a,s.b+o.b)
    __radd__=__add__
    def __neg__(s): return I(-s.b,-s.a)
    def __sub__(s,o): return s+(-I._c(o))
    def __mul__(s,o): o=I._c(o); v=[s.a*o.a,s.a*o.b,s.b*o.a,s.b*o.b]; return I(min(v),max(v))
    __rmul__=__mul__
    def inv(s): assert s.a*s.b>0; return I(1/s.b,1/s.a)
class Du:                                            # value and gradient over a base type (Fr or I)
    def __init__(s,x,g): s.x,s.g=x,g
    def _c(s,o): return o if isinstance(o,Du) else Du(s.x*0+o,[y*0 for y in s.g])
    def __add__(s,o): o=s._c(o); return Du(s.x+o.x,[a+b for a,b in zip(s.g,o.g)])
    __radd__=__add__
    def __mul__(s,o): o=s._c(o); return Du(s.x*o.x,[a*o.x+b*s.x for a,b in zip(s.g,o.g)])
    __rmul__=__mul__
    def __truediv__(s,o):
        o=s._c(o); i=o.x.inv() if isinstance(o.x,I) else 1/o.x; q=s.x*i; return Du(q,[(a-q*b)*i for a,b in zip(s.g,o.g)])
    def __pow__(s,n):
        r=s._c(1)
        for _ in range(n): r=r*s
        return r
var={'A':('t','b','y'),'B':('t','b','y'),'C':('p','b','s')}
def charges(br,x):
    n=len(x); T=type(x[0]); X=[Du(I._c(a) if T is I else a,[T(int(i==j)) for j in range(n)]) for i,a in enumerate(x)]; return table('charges_%s.txt'%br,NS(one=X[0]._c(1)),dict(zip(var[br],X)))
def det(M):
    M=[r[:] for r in M]; d=Fr(1)
    for c in range(len(M)):
        p=next((r for r in range(c,len(M)) if M[r][c]!=0),None)
        if p is None: return Fr(0)
        if p!=c: M[c],M[p]=M[p],M[c]; d=-d
        d*=M[c][c]
        for r in range(c+1,len(M)): q=M[r][c]/M[c][c]; M[r]=[a-q*b for a,b in zip(M[r],M[c])]
    return d
wt=dict(J_S1=3,J_S2=3,Q=2,D=1)
for br,x in (('A',(2,Fr(1,3),Fr(1,2))),('B',(2,Fr(1,3),Fr(1,4))),('C',(Fr(3,4),Fr(1,5),2)),('C',(1,0,2))):
    ch=charges(br,[Fr(a) for a in x]); d=det([[w*ch[k].x]+ch[k].g for k,w in wt.items()])       # d/dL' at L'=1 gives the weight
    check('(a) branch %s at (%s)=(%s): Jacobian = %.6g, not zero'%(br,','.join(var[br]),','.join(map(str,x)),float(d)),d!=0)
def inv3(M):
    c=lambda i,j:M[(i+1)%3][(j+1)%3]*M[(i+2)%3][(j+2)%3]-M[(i+1)%3][(j+2)%3]*M[(i+2)%3][(j+1)%3]
    d=sum(M[0][j]*c(0,j) for j in range(3)); return [[c(j,i)/d for j in range(3)] for i in range(3)]
def F(ch): return [ch['Q']**2/ch['D']**4,ch['J_S1']/ch['D']**3,ch['J_S2']*ch['Q']/ch['D']**5]     # invariant under reversal of m1, m2
for xa,xc in (((Fr(29,8),Fr(-17,20),Fr(-16,25)),('1.563910781','-0.980066878','37.935209157')),((Fr(27,10),Fr(-79,100),Fr(-43,50)),('1.21451966','0.874349171','14.665527945'))):
    a=charges('A',xa); tg=[f.x for f in F(a)]; mA=a['M'].x/a['D'].x**2; x=[Fr(s) for s in xc]
    for _ in range(4):
        v=F(charges('C',x)); Y=inv3([f.g for f in v]); x=[Fr(round((x[i]-sum(Y[i][j]*(v[j].x-tg[j]) for j in range(3)))*2**80),2**80) for i in range(3)]
    v=F(charges('C',x)); Y=[[Fr(round(e*2**60),2**60) for e in r] for r in inv3([f.g for f in v])]; rad=Fr(1,10**9); B=[I(u-rad,u+rad) for u in x]; V=F(charges('C',B)); ok=True
    for i in range(3):
        k=I(x[i]-sum(Y[i][j]*(v[j].x-tg[j]) for j in range(3)))
        for l in range(3):
            e=I(int(i==l))
            for j in range(3): e=e-V[j].g[l]*Y[i][j]
            k=k+e*I(-rad,rad)
        ok=ok and B[i].a<k.a and k.b<B[i].b
    dom=0<B[0].a and B[0].b**2<3 and abs(x[1])+rad<1 and (2*B[2]*B[0]-B[0]*B[0]-I(1)).a>0; c=charges('C',B); mC=(c['M']/c['D']**2).x
    check('(b) A ring (t,b,y)=(%s) and C ring near (p,b,s)=(%s): same Q^2/D^4, J_S1/D^3, J_S2 Q/D^5; M/D^2 = %.5f and %.5f'%(','.join(map(str,xa)),','.join('%.8f'%float(u) for u in x),float(mA),float(mC.a)),ok and dom and not (mC.a<=mA<=mC.b))
finish('extremal_charges')
