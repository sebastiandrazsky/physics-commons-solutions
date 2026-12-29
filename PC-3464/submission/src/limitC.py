# Branch C is the limit eps->0 of the family (Section 5.3): u=-1+eps U, v=-1+eps V, w=4+eps^2, q^2 k E = 1-s eps, i.e. q=Q0 sg/eps,
# Q0^2 E0=1, E0=(1-3m)(1+m), sg^2=(1-s eps)/(1-m^2 Q0^2 eps^2). Exact power series in eps, c kept free; result compared with data/metric_C.txt.
from exact import *
from math import comb
import time
t0=time.time(); D=polys(); K=Field(['e','U','V','m','Q','c','b','s']); e,U,V,m,Q,c,b,s=[x.n for x in K.gens]; ctx=K.ctx; one=K._1; Z=ctx.from_dict({})
def mul(A,B,n): return ctx.from_dict({k:x for k,x in (A*B).to_dict().items() if k[0]<=n})
# sg as a series with rational coefficients: store 4^k-scaled integers -> use sg(e)=sum a_k e^k with a_k = A_k/2^(2k)
def series(n):
    # y=(1-s e)*sum (m^2Q^2e^2)^k ; sqrt(1+x)=sum binom(1/2,k) x^k, binom(1/2,k)*4^k is an integer
    inv=one; t=one
    for _ in range(n//2): t=mul(t,m**2*Q**2*e**2,n); inv=inv+t
    x=mul(one-s*e,inv,n)-one; R=one*4**n; t=one
    for k in range(1,n+1):
        t=mul(t,x,n); a=1
        for i in range(k): a=a*(1-2*i)            # binom(1/2,k)=prod(1-2i)/(2^k k!)
        f=1
        for i in range(1,k+1): f*=i
        q=a*4**k; assert q%(2**k*f)==0; R=R+t*(q//(2**k*f)*4**(n-k))
    return R                                        # = 4^n sg + O(e^(n+1))
def lead(nm,want):
    """coefficients of eps^j, j<=want, of the polynomial nm; returns (all lower ones vanish mod Q^2E0=1, coefficient at eps^want as [(q-power,scale,poly)])"""
    P=D[nm]; qd=max(t[4] for t in P); n=want+qd; sg=series(n); sp=[one]
    for i in range(qd): sp.append(mul(sp[-1],sg,n))
    tot={}                                          # order -> polynomial (scaled by 4^(n*qd))
    byq={}
    for t in P: byq.setdefault(t[4],{}).setdefault(t[:3],[]).append(t)
    for qe,G in byq.items():
        nn=want+qe; acc={}
        for (i,j,w),L in G.items():
            for a in range(min(i,nn)+1):
                for bb in range(min(j,nn-a)+1):
                    for z in range(min(w,(nn-a-bb)//2)+1):
                        cz=comb(i,a)*(-1)**(i-a)*comb(j,bb)*(-1)**(j-bb)*comb(w,z)*4**(w-z)
                        for t in L: k=(a+bb+2*z,a,bb,t[3],0,t[5],t[6],0); acc[k]=acc.get(k,0)+cz*t[7]
        S=mul(ctx.from_dict({k:x for k,x in acc.items() if x}),sp[qe],nn)*4**(n*(qd-qe))*Q**qe
        for k,x in S.to_dict().items(): tot.setdefault(int(k[0])-qe,{}); d=tot[int(k[0])-qe]; kk=(0,)+tuple(k[1:]); d[kk]=d.get(kk,0)+x
    return {j:ctx.from_dict({k:x for k,x in d.items() if x}) for j,d in tot.items()},4**(n*qd)
E0=(1-3*m)*(1+m)
def reduce(P):
    """P polynomial in Q with Q^2=1/E0 : returns (A,B,k) with P=(A+Q B)/E0^k"""
    d={}
    for k,x in P.to_dict().items(): d.setdefault(int(k[4]),{})[tuple(k[:4])+(0,)+tuple(k[5:])]=x
    M=max([j//2 for j in d]+[0]); R=[Z,Z]
    for j,x in d.items(): R[j%2]=R[j%2]+ctx.from_dict(x)*E0**(M-j//2)
    return R[0],R[1],M
K2=Field(['U','V','p','b','s']); U2,V2,p2,b2,s2=K2.gens; o2=K2.one
par=dict(U=U2,V=V2,p=p2,b=b2,s=s2); C=table('metric_C.txt',K2,par)
m2=(1-p2**2)/(3+p2**2); Q2=(3+p2**2)/(4*p2); c2=-b2*(3*m2-b2**2)/(1-3*m2*b2**2)
check('Q0^2 E0 = 1 for m=(1-p^2)/(3+p^2), Q0=(3+p^2)/(4p)',Q2*Q2*(1-3*m2)*(1+m2)==o2)
def num(P):
    return subst(K2,[(int(k[1]),int(k[2]),int(k[3]),int(k[5]),int(k[6]),int(k[7]),0,int(x)) for k,x in P.to_dict().items()] or [(0,)*8],U2,V2,m2,c2,b2,s2,o2)
for nm,want in (('X',2),('at',2),('ap',2),('as',2),('Npp',4),('Nps',4),('Nss',4),('Ntp',4),('Nts',4),('ntt',6)):
    T,sc=lead(nm,want); low=all((lambda r:r[0]==0 and r[1]==0)(reduce(T[j])) for j in T if j<want)
    A,B,k=reduce(T[want]); val=(num(A)+Q2*num(B))/((1-3*m2)*(1+m2))**k/sc
    check('%s = eps^%d %s_C + O(eps^%d), %s_C as in metric_C.txt'%(nm,want,nm,want+1,nm),low and val==C[nm],'%.0f s'%(time.time()-t0))
finish('limitC')
