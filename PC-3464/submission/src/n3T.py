# Certificate for dT(nu) != 0 on the horizon v=x2 (Section 3.2). Exact arithmetic; the vectors n1, n2, nu are read from proof.md.
from exact import *
from math import comb,lcm
from fractions import Fraction as Fr
def det3(a,b,c): return a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])+a[2]*(b[0]*c[1]-b[1]*c[0])
def vectors(K,w,r,h,m,q,b):
    one=K.one; par=formulas('par',dict(w=w,m=m,q=q,b=b),one); t=formulas('tau',dict(par,r=r),one); nu=formulas('nu',dict(par,h=h),one)
    return par,(t['tau1'],par['pph'],-par['pps']),(t['tau2'],par['pps'],-par['pph']),(nu['nut'],nu['nuf'],nu['nup'])
# ---------------------------------------------------------------- m != 0
K=Field(['p','h','m','q','B']); p,th,m,q,B=K.gens; one=K.one            # p=rho, h=theta
base=formulas('horpar',dict(rho=p,theta=th),one); r,x2,m2=base['r'],base['x2'],base['msq']; w=(r+1)**2/r
check('x2 is a root of q2',m2*x2*x2-(1+m2-m2*w)*x2+1==0*one)
check('theta+1/theta = J, J = z(1-m^2(w-3))/(1-m^2)',(p+1/p)*(1-m2*(w-3))/(1-m2)==th+1/th)
def red(x):                                         # num/den -> (a,b) with x=a+b m, using m^2=m2
    def rd(P):
        g={}; a=[0*one,0*one]
        for e,c in P.to_dict().items(): g.setdefault(int(e[2]),{})[(e[0],e[1],0,e[3],e[4])]=c
        for j,D in g.items(): a[j%2]=a[j%2]+K.R(K.ctx.from_dict(D))*m2**(j//2)
        return a
    n,d=rd(x.n),rd(x.d); N=d[0]*d[0]-d[1]*d[1]*m2; return ((n[0]*d[0]-n[1]*d[1]*m2)/N,(n[1]*d[0]-n[0]*d[1])/N)
par,n1,n2,nu=vectors(K,w,r,x2,m,q,(B-1)/(B+1))
D=red(det3(n1,n2,nu)*par['n3']/(1-par['c']**2)*(B+1)**6)
class E:                                            # a+b m with a,b rational in (rho,theta)
    def __init__(s,a,b=None): s.a,s.b=a,(0*one if b is None else b)
    def __add__(s,o): return E(s.a+o.a,s.b+o.b)
    def __sub__(s,o): return E(s.a-o.a,s.b-o.b)
    def __mul__(s,o): return E(s.a*o.a+s.b*o.b*m2,s.a*o.b+s.b*o.a) if isinstance(o,E) else E(s.a*o,s.b*o)
    __rmul__=__mul__
    def zero(s): return s.a==0*one and s.b==0*one
def split(x):
    assert free(K.R(x.d),3) and free(K.R(x.d),4); g={}
    for e,c in x.n.to_dict().items(): g.setdefault((int(e[4]),int(e[3])),{})[(e[0],e[1],0,0,0)]=c
    return {k:K.R(K.ctx.from_dict(d),x.d) for k,d in g.items()}
sa,sb=split(D[0]),split(D[1]); assert all(l<=6 and j<=6 for l,j in list(sa)+list(sb))
c0=sa[0,0]; assert (0,0) in sa
cf=[[E(sa.get((l,j),0*one),sb.get((l,j),0*one)) for j in range(7)] for l in range(7)]     # coefficient of B^l q^j
# normalisation: Delta(q=0,b=0) = coefficient sum/64 at q=0
s00=E(0*one)
for l in range(7): s00=s00+cf[l][0]
s00=s00*(one/64); check('Delta(q=b=0) does not contain m',s00.b==0*one); cf=[[x*(one/s00.a) for x in y] for y in cf]
M=E(0*one,one); I=E(one); k=w-4; Ee=(I-M)*(I-M)-M*M*w; kE=Ee*k
S=[]
for l in range(7):
    y=[cf[l][0],cf[l][1]]
    for j in range(2,5): y.append(cf[l][j]-kE*y[j-2])
    S.append(y)
    if not all((cf[l][j]-kE*y[j-2]).zero() for j in (5,6)): check('Delta = (1+al) S4, S4 of degree 4 in q',False); finish('n3T')
check('Delta = (1+al) S4, S4 of degree 4 in q',True)
A,Bq,C=[[S[l][j] for l in range(7)] for j in (0,1,2)]
ok=all(C[l].zero() and (S[l][3]-kE*Bq[l]).zero() and (S[l][4]+kE*kE*A[l]).zero() for l in (0,2,4,6)) and all((S[l][3]+kE*Bq[l]).zero() and (S[l][4]-kE*kE*A[l]).zero() for l in (1,3,5)) and Bq[3].zero()
check('s_l = (1-al^2) A_l + q(1+al) B_l for even l;  (1+al^2) A_l + q(1-al) B_l + q^2 C_l for odd l; B_3 = 0',ok)
check('s_(6-l)(q) = s_l(-q)',all((A[l]-A[6-l]).zero() and (Bq[l]+Bq[6-l]).zero() and (C[l]-C[6-l]).zero() for l in range(7)))
omk=(I-M)*k; fun={}
for l in (0,2):
    for sg in (1,-1): fun['s%d, y=%+d'%(l,sg)]=omk*A[l]+Bq[l]*(sg*one)
a0=omk*omk*A[1]; a1=omk*Bq[1]; a2=C[1]+kE*A[1]*(2*one)
fun['s1, y=0']=a0; fun['s1, 4 a0 a2-a1^2']=a0*a2*(4*one)-a1*a1; fun['s3, y=0']=A[3]; fun['s3, y^2=1']=omk*omk*A[3]+C[3]+kE*A[3]*(2*one)
# ---------- positivity on 0<rho<theta<1
val=lambda P,x,y:sum(int(c)*x**int(e[0])*y**int(e[1]) for e,c in P.to_dict().items())
sgn=lambda x:(x>0)-(x<0)
def bern_nonneg(P):   # P(s*theta,theta) on the unit square: all Bernstein coefficients >=0, not all 0 (one box, no subdivision)
    d={(int(e[0]),int(e[0])+int(e[1])):int(c) for e,c in P.to_dict().items()}; ms=min(e[0] for e in d); mh=min(e[1] for e in d); d={(a-ms,b-mh):c for (a,b),c in d.items()}
    n=max(e[0] for e in d); k_=max(e[1] for e in d)
    X=[sum(Fr(comb(i,a)*comb(j,b),comb(n,a)*comb(k_,b))*c for (a,b),c in d.items() if a<=i and b<=j) for i in range(n+1) for j in range(k_+1)]
    return all(x>=0 for x in X) and any(x>0 for x in X)
def positive(x,extra=1):     # x rational function of (rho,theta), >0 on 0<rho<theta<1
    s=1
    for P in (x.n,x.d):
        f=P.factor(); s*=sgn(int(f[0]))
        for g,e in f[1]:
            t=sgn(val(g,Fr(1,3),Fr(1,2))); 
            if not bern_nonneg(g if t>0 else -1*g): return False
            s*=t**int(e)
    return s>0
def edge(x):          # the same on theta=1, 0<rho<1 : univariate factors, Bernstein form with subdivision
    s=1
    for P in (x.n,x.d):
        d={}
        for e,c in P.to_dict().items(): d[int(e[0])]=d.get(int(e[0]),0)+int(c)
        d={a:c for a,c in d.items() if c}
        if not d: return False
        lo=min(d); n=max(d)-lo; co=[Fr(d.get(lo+i,0)) for i in range(n+1)]
        while n and sum(co)==0:                      # remove factors (1-rho), positive on (0,1)
            y=[];a=Fr(0)
            for c in co[:-1]: a+=c; y.append(a)
            co=y; n-=1
        b=[sum(Fr(comb(i,a),comb(n,a))*co[a] for a in range(i+1)) for i in range(n+1)]; st=[b]; t=sgn(b[0]) or sgn(b[-1]); cnt=0
        while st:
            b=st.pop(); cnt+=1
            if all(x*t>0 for x in (b[0],b[-1])) and all(x*t>=0 for x in b): continue
            if cnt>200: return False
            W=b; L=[W[0]]; R=[W[-1]]
            while len(W)>1: W=[(x+y)/2 for x,y in zip(W,W[1:])]; L.append(W[0]); R.append(W[-1])
            st+=[L,R[::-1]]
        s*=t
    return s>0
for nm,x in fun.items():
    N=x.a*x.a-x.b*x.b*m2; ok=positive(x.a) and positive(N); check('S4 > 0, '+nm+': a>0 and a^2-a\'^2 m^2>0 on 0<rho<theta<1',ok)
    if nm[:2] in ('s2','s3'): check('   the same on theta=1 (extremal, both signs of m)',edge(x.a) and edge(N))
# ---------------------------------------------------------------- m = 0: x2=1, c=b^3
K=Field(['r','q','b']); r,q,b=K.gens; one=K.one; w=(r+1)**2/r; par,n1,n2,nu=vectors(K,w,r,one,0*one,q,b); al,vs,c=par['al'],par['vs'],par['c']
check('m=0: Delta = -(r+1)(1+al)( (1-al^2 c^2) - [c vs (1+al)+al(1-c^2)]/r )',det3(n1,n2,nu)*par['n3']/(1-c*c)==-1*(r+1)*(1+al)*((1-al**2*c**2)-(c*vs*(1+al)+al*(1-c*c))/r))
finish('n3T')
