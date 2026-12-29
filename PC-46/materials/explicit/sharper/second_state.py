# Second evaluation, part 1: the formal solution for a/M=1 to order q in mu and its residual, with series arithmetic, linear solver and surface rows
# written separately from range_start.py. Shared with it: the interior rows of rows.py.     usage: second_state.py 9     writes second_state9.json
# Element = list over orders n in mu of (dict i -> arb_poly in rho : coefficient of T^i, rem), rem >= norm W of the omitted part.
import sys,os,time,json
from fractions import Fraction as Q
from flint import arb,arb_poly,arb_mat,ctx
ctx.prec=340
import rows
R1=arb(11)/10; ZW=arb(4)*arb(10)**11; DS=60; DM=130; INF=1+1e-10
W1=[float((R1**k).abs_upper())*INF for k in range(2*DM+400)]; WZ=[float((ZW**k).abs_upper())*INF for k in range(26)]
up=lambda x: float(x.abs_upper())*INF
def pn(p): return sum(up(c)*W1[k] for k,c in enumerate(p.coeffs()))*INF
X=arb_poly([0,1]); P1=arb_poly([1])
class C:
    __slots__=('d','r','_n')
    def __init__(s,d=None,r=0.0): s.d=d or {}; s.r=r; s._n=None
    def n(s):
        if s._n is None: s._n=sum(pn(p)*WZ[abs(i)] for i,p in s.d.items())*INF
        return s._n
    def cut(s):
        for i,p in list(s.d.items()):
            if p.degree()>DM:
                cs=p.coeffs(); s.r+=sum(up(c)*W1[k+DM+1] for k,c in enumerate(cs[DM+1:]))*WZ[abs(i)]*INF; s.d[i]=arb_poly(cs[:DM+1])
        return s
def cadd(a,b,sg=1):
    d=dict(a.d)
    for i,p in b.d.items(): q=p if sg==1 else p*sg; d[i]=d[i]+q if i in d else q
    return C(d,(a.r+b.r*(abs(float(sg)) if sg!=1 else 1))*INF)
def cacc(d,a,b):
    for i,p in a.d.items():
        for k,q in b.d.items(): t=p*q; j=i+k; d[j]=d[j]+t if j in d else t
def rem2(a,b): return 0.0 if a.r==0 and b.r==0 else ((a.n()+a.r)*b.r+a.r*b.n())*INF
def iszero(a): return not a.d and a.r==0
class S:
    NM=16
    __slots__=('a',)
    def __init__(s,a): s.a=a
    def lo(s): return next((n for n,x in enumerate(s.a) if x is not None),99)
    def __add__(s,o):
        if not isinstance(o,S): o=con(o)
        return S([y if x is None else x if y is None else cadd(x,y) for x,y in zip(s.a,o.a)])
    __radd__=__add__
    def __neg__(s): return S([None if x is None else C({i:-p for i,p in x.d.items()},x.r) for x in s.a])
    def __sub__(s,o): return s+(-o if isinstance(o,S) else con(-o))
    def __mul__(s,o):
        if not isinstance(o,S): o=con(o)
        return S([conv(s.a,o.a,n,0,n) for n in range(len(s.a))])
    __rmul__=__mul__
    def __pow__(s,k):
        r=s
        for _ in range(k-1): r=r*s
        return r
def conv(a,b,n,k0,k1,w=None):   # sum_{k0<=k<=k1} w(k) a_k b_{n-k}
    d={}; r=0.0; any_=False
    for k in range(k0,k1+1):
        x,y=a[k],b[n-k]
        if x is None or y is None: continue
        any_=True
        if w: x=C({i:p*w(k) for i,p in x.d.items()},x.r*abs(float(w(k)))*INF)
        cacc(d,x,y); r+=rem2(x,y)
    return C(d,r*INF).cut() if any_ else None
def sc(x,f): return None if x is None else C({i:p*f for i,p in x.d.items()},x.r*abs(float(f))*INF)
def fr(x): return arb(x.numerator)/x.denominator if isinstance(x,Q) else arb(x)
def con(c,n=0,i=0,k=0,r=0.0):
    a=[None]*S.NM; c=fr(c)
    if n<S.NM and not c.is_zero(): a[n]=C({i:arb_poly([0]*k+[c])},r)
    return S(a)
class Ops:
    def c(s,x): return con(x)
    def exp(s,x):
        assert x.a[0] is None; N=len(x.a); E=[C({0:P1})]+[None]*(N-1)
        for n in range(1,N): E[n]=sc(conv(x.a,E,n,1,n,lambda k:arb(k)),arb(1)/n)
        return S(E)
    def one0(s,x): assert set(x.a[0].d)=={0} and x.a[0].r==0 and x.a[0].d[0].degree()==0 and (x.a[0].d[0].coeffs()[0]-1).contains(0)
    def inv(s,x):
        s.one0(x); N=len(x.a); I=[C({0:P1})]+[None]*(N-1)
        for n in range(1,N): I[n]=sc(conv(x.a,I,n,1,n),arb(-1))
        return S(I)
    def sqrt(s,x):
        s.one0(x); N=len(x.a); I=[C({0:P1})]+[None]*(N-1)
        for n in range(1,N):
            c=conv(I,I,n,1,n-1) if n>1 else None; t=S([x.a[n]])-S([c]) if False else None
            z=x.a[n]
            if c is not None: z=sc(c,arb(-1)) if z is None else cadd(z,c,arb(-1))
            I[n]=sc(z,arb(1)/2)
        return S(I)
    def ln(s,x):
        s.one0(x); N=len(x.a); L=[None]*N
        for n in range(1,N):
            c=conv(L,x.a,n,1,n-1,lambda k:arb(k)) if n>1 else None; z=x.a[n]
            if c is not None: c=sc(c,arb(-1)/n); z=c if z is None else cadd(z,c)
            L[n]=z
        return S(L)
O=Ops()
# ---- constants, Xi_0
def Phi(b,x,N=140):
    s=arb(0); t=arb(1)
    for k in range(N): s+=t; t=t*(-x)/(k+1)/(b+k)
    return s+arb(0,1e-120)
def lam0():
    j2=lambda x:(3/x**3-1/x)*x.sin()-3*x.cos()/x**2
    a,b=arb("5.76"),arb("5.77")
    for _ in range(400):
        m=((a+b)/2).mid()
        if (j2(a.mid())*j2(m)).upper()<0: b=m
        else: a=m
        if (b-a).upper()<arb(2)**-320: break
    assert (j2(a)*j2(b)).upper()<0; return a.union(b)
lam=lam0(); A=5/(2*lam); th=lam*lam/4; h52=arb(5)/2
PT=Phi(h52,th)
def Gc(N):
    t=arb(1); g=[]
    for k in range(N): g.append(-t/PT); t=t*(-th)/(k+1)/(h52+k)
    g[0]+=1; return g
NG=80; Gk=Gc(NG); Gp=arb_poly(Gk)
gtail=sum((up(c)*(k+3)**4*W1[k] for k,c in list(enumerate(Gc(130)))[NG:]))*10+1e-150
def peak():
    f=lambda r:(2*r*Gp(r)+r*r*Gp.derivative()(r)); a,b=arb("0.4"),arb("0.46")
    assert f(a).lower()>0 and f(b).upper()<0
    for _ in range(400):
        m=((a+b)/2).mid()
        if f(m).lower()>0: a=m
        elif f(m).upper()<0: b=m
        else: break
        if (b-a).upper()<arb(2)**-300: break
    return a.union(b)
rs=peak(); Ms=rs*rs*Gp(rs); Lam=A*Ms/4; ell2=lam*lam
# ---- harmonic fields: list over m of arb_poly
def hzero(N): return [arb_poly([])]*(N+1)
def hadd(f,g,s=1): N=max(len(f),len(g)); return [(f[m] if m<len(f) else arb_poly([]))+(g[m]*s if m<len(g) else arb_poly([])) for m in range(N)]
def toC(f,r=0.0):
    d={}
    for m,g in enumerate(f):
        if g.degree()<0: continue
        d[-m]=d.get(-m,arb_poly([]))+g
        if m: d[m]=d.get(m,arb_poly([]))+g*X**(2*m)
    return C(d,r)
def rdr(g): return g.derivative()*X
def Vf(f,bar):   # V (bar=0) or Vbar (bar=1): zeta^{2m}=T^-m, zetabar^{2m}=rho^{2m}T^m
    d={}
    for m,g in enumerate(f):
        if g.degree()<0: continue
        h=rdr(g)
        for i,z in ((-m,X**0),(m,X**(2*m))) if m else ((0,X**0),):
            t=h+(g*(2*m) if m and ((i<0)!=bool(bar)) else 0*X); d[i]=d.get(i,arb_poly([]))+t*z
    return C(d)
def shift(p,k=1): cs=p.coeffs(); assert all(c.is_zero() for c in cs[:k]),cs[:k]; return arb_poly(cs[k:])
def flat(f):     # (rho^i c_m)^flat = 2i rho^{i-1}c_m - 4m rho^i sum_{k=0}^{2m-2} zeta^k zetabar^{2m-2-k}
    o=hzero(len(f)-1); o=list(o)
    for m,g in enumerate(f):
        o[m]=o[m]+g.derivative()*2
        if m:
            o[m-1]=o[m-1]-g*(4*m)
            for j in range(m-1): o[j]=o[j]-g*(4*m)*X**(m-1-j)
    return toC(o)
def bHf(H):
    o=list(hzero(len(H)-1))
    for m,c in enumerate(H):
        for j in range(m+1): o[j]=o[j]+arb_poly([c])*X**(m-j)
    return o
def Lap(f,nu2):  # (4.4), nu=nu2/2
    nu=arb(nu2)/2; o=[]
    for m in range(len(f)):
        g=f[m]; t=g.derivative().derivative()*X*4+g.derivative()*(4*(2*m+1+nu))
        for k in range(m+1,len(f)): t=t-f[k]*X**(k-1-m)*(8*nu*k)
        o.append(t)
    return o
def solve(q,nu2,bc,l2=None):  # Lap F + l2 F = q, F=sum bc_m c_m on S
    nu=arb(nu2)/2; N=len(q)-1; f=[None]*(N+1)
    for m in range(N,-1,-1):
        r=q[m]
        for k in range(m+1,N+1): r=r+f[k]*X**(k-1-m)*(8*nu*k)
        cs=r.coeffs()[:DM+1]; cs+=[arb(0)]*(DM+1-len(cs)); g=[arb(0)]
        for k in range(DM): g.append((cs[k]-(l2*g[k] if l2 is not None else 0))/(4*(k+1)*(k+2*m+1+nu)))
        g=arb_poly(g)
        if l2 is None: g=g+(bc[m]-g(arb(1)))
        else:
            t=arb(1); ph=[]
            for k in range(DM+1): ph.append(t); t=t*(-l2/4)/(k+1)/(k+2*m+1+nu)
            ph=arb_poly(ph); g=g+ph*((bc[m]-g(arb(1)))/ph(arb(1)))
        f[m]=g
    return f
def rnd(f,zero1): # midpoints, degree DS; zero1: value 0 at rho=1
    o=[]
    for g in f:
        cs=[c.mid() for c in g.coeffs()[:DS+1]]
        if zero1 and cs: cs[0]=-sum(cs[1:],arb(0))
        o.append(arb_poly(cs))
    return o
def fromC(c,N): return [c.d.get(-m,arb_poly([])) for m in range(N+1)]
def lau(c,i): p=c.d.get(i); return p.coeffs()[0] if p is not None and p.degree()>=0 else arb(0)
Yf=C({0:arb_poly([0,arb(1)/2]),-1:arb_poly([-arb(1)/4]),1:arb_poly([0,0,-arb(1)/4])})
def state0():
    x02=A*A*(144*ell2/175-16); X0=x02.sqrt(); h03=(x02-3)/4; h01=h03/3-(arb(10)-arb(27)/15-arb(117)/25+arb(181)/70+arb(1)/2)/3
    chi=[Gp*A]; al=[(arb_poly([-arb(1)/10,arb(1)/10])-Gp*(1/ell2))*(12*lam*A)-2]
    yG=[Gp*X*(arb(1)/2),Gp*(-arb(1)/4)]; g0=arb_poly([-arb(27)/5,-arb(117)/5,arb(181)/10])
    src=[yG[0]*(12*ell2*A*A)+g0,yG[1]*(12*ell2*A*A)]
    v=solve(src,1,[arb(2)/3-arb(1)/2+arb(3)/4,arb(3)/8]); v=[arb_poly(g.coeffs()[:NG+2]) for g in v]
    H=[h01,h03]; u=hadd(v,[arb_poly([0,H[0]]),arb_poly([0,H[1]/2])]); tau=2*(u[0](arb(1))+2*u[1](arb(1)))
    return dict(chi=chi,al=al,bs=hzero(1),k=hzero(1),v=v,H=H,E=[arb(0)]*2,be=[arb(0)]*2,X=[X0,arb(0)],Bs=[arb(0)]*2,tau=tau)
def Hstar(Bs):   # (1-2i)Hs_i=B_i-B_{i-1}
    N=len(Bs)-1; b=lambda i:Bs[abs(i)] if abs(i)<=N else arb(0); return {i:(b(i)-b(i-1))/(1-2*i) for i in range(-N,N+2)}
def fields(st):  # chi, al, b, kap, u in harmonic form
    H=st['H']; b=hadd(st['bs'],bHf(H)); kap=hadd(st['k'],[arb_poly([H[0]])]+[arb_poly([c*(2*m+1)/2]) for m,c in enumerate(H) if m])
    u=hadd(st['v'],[arb_poly([0,H[0]])]+[arb_poly([0,c/2]) for m,c in enumerate(H) if m]); return dict(chi=st['chi'],al=st['al'],b=b,kap=kap,u=u)
def evaluate(sts,NM,want=None):
    """rows of F at orders n<NM-2k; returns dict row-> list of C (order n)"""
    S.NM=NM; q=len(sts)-1; F=[fields(s) for s in sts]; z=gtail*1e3
    ser=lambda f: S([f(n) if n<=q else None for n in range(NM)])
    rr=lambda n: z*WZ[1] if n==0 else 0.0
    def ra(c,n): c.r=rr(n); return c
    val={k:ser(lambda n:ra(toC(F[n][k]),n)) for k in('chi','al','b','kap','u')}
    vv={k:ser(lambda n:ra(Vf(F[n][k],0),n)) for k in('chi','al','b','u')}; vb={k:ser(lambda n:ra(Vf(F[n][k],1),n)) for k in vv}
    fl={k:ser(lambda n:ra(flat(F[n][k]),n)) for k in vv}
    e=con(1,2); rho=con(1,0,0,1); y=S([Yf]+[None]*(NM-1)); tau=ser(lambda n:C({0:arb_poly([sts[n]['tau']])}))
    s=y*val['chi']; il=-1/Lam; K=max(len(x['E']) for x in sts); one=con(1)
    sg=[one]; 
    for k in range(1,K+1): sg.append(sg[-1]*s*il)          # (-s/Lam)^k
    co=lambda nm,k: ser(lambda n:C({0:arb_poly([sts[n][nm][k]])}) if k<len(sts[n][nm]) and not sts[n][nm][k].is_zero() else None)
    Ec=[co('E',k) for k in range(K)]; Bc=[co('be',k) for k in range(K)]
    lc=lambda c0,cs: sum((cs[k]*sg[k] for k in range(K) if cs[k].lo()<99),con(c0))
    L1=lc(lam,Ec); Lp=lc(lam,[Ec[k]*(k+1) for k in range(K)]); Bp=lc(ell2*A,Bc); I2=lc(lam/2,[Ec[k]*(arb(1)/(k+2)) for k in range(K)])
    bt=[None,con(ell2*A)+Bc[0]]+[Bc[k]*(arb(1)/(k+1)) for k in range(1,K)]   # B(ts)=sum_p bt_p t^p s sg^{p-1}
    pw=lambda p: s*sg[p-1] if p-1<len(sg) else None
    B=sum((bt[p]*pw(p) for p in range(1,K+1) if bt[p].lo()<99),con(0))
    that=O.exp(e*(-2))*(one+e**3*tau); rt=O.sqrt(that); it=O.inv(that)
    J1=con(0); cur={0:one}; bin_=Q(1); em=con(1)
    for j in range(1,NM//4+2):
        nx={}
        for P,c in cur.items():
            for p in range(1,K+1):
                if bt[p].lo()<99:
                    t=c*bt[p]*it*2
                    if t.lo()+4*(j-1)<NM: nx[P+p]=nx[P+p]+t if P+p in nx else t
        cur=nx; bin_=bin_*(Q(1,2)-(j-1))/j; ex=con(1,4*(j-1))
        if 4*(j-1)>=NM: break
        for P,c in cur.items():   # s^j sg^{P-j}
            t=c*ex
            if t.lo()>=NM: continue
            m=t*rt*fr(bin_/(P+1))
            for _ in range(j): m=m*s
            if P>j: 
                for _ in range(P-j): m=m*s*il
            J1=J1+m
    def dv(x): return S([None if c is None else C({i:shift(p) for i,p in c.d.items()},c.r/1.1*INF) for c in x.a])
    gc={}
    def gr(f,g):
        k=tuple(sorted((f,g)))
        if k not in gc: gc[k]=dv(vv[f]*vb[g]+vb[f]*vv[g])*2
        return gc[k]
    a=dict(e=e,rho=rho,y=y,tau=tau,L1=L1,Lp=Lp,B=B,Bp=Bp,J1=J1,I2=I2,gr=gr,fl=lambda k:fl[k],rd=lambda k:vv[k]+vb[k],**val)
    G=rows.interior(O,a); out={}; lap=(('chi',3,1),('al',3,1),('b',2,1),('kap',0,2),('u',1,1))
    for r,(g,k) in enumerate(zip(G,rows.KI)):
        L=[]
        for n in range(NM-2*k):
            c=g.a[n+2*k] or C()
            if n<=q: nm,nu2,f=lap[r]; c=cadd(c,toC([p*f for p in Lap(F[n][nm],nu2)],1e2*z*WZ[1]*1e4 if n==0 else 0.0))
            L.append(c)
        out['r%d'%(r+1)]=L
        out['low%d'%(r+1)]=max([0.0]+[(g.a[n].n()+g.a[n].r) for n in range(2*k) if g.a[n] is not None])
    out.update(surf(sts,F,NM)); return out
def lC(d): return C({i:arb_poly([c]) for i,c in d.items() if not c.is_zero()})
def surf(sts,F,NM):
    q=len(sts)-1; ser=lambda f: S([lC(f(n)) if n<=q else None for n in range(NM)])
    def sym(l): d={0:l[0]}; [d.update({m:c,-m:c}) for m,c in enumerate(l) if m]; return d
    val=lambda k:ser(lambda n:sym([g(arb(1)) for g in F[n][k]]))
    def v1(k,n):
        d={}
        for m,g in enumerate(F[n][k]):
            t=g.derivative()(arb(1)); d[m]=d.get(m,arb(0))+t
            if m: d[-m]=t+2*m*g(arb(1))
        return d
    for nm in F[0]: pass
    HT=lambda sgn,w: ser(lambda n:{sgn*m:c*(2*m+1 if w else 1) for m,c in enumerate(sts[n]['H'])})
    H1,H2,dh,dhb=HT(-1,0),HT(1,0),HT(-1,1),HT(1,1); Hs=ser(lambda n:Hstar(sts[n]['Bs'])); Hs2=ser(lambda n:{-i:c for i,c in Hstar(sts[n]['Bs']).items()})
    Bs=ser(lambda n:sym(sts[n]['Bs'])); Xs=ser(lambda n:sym(sts[n]['X'])); tau=ser(lambda n:{0:sts[n]['tau']})
    e=con(1,2); e2=con(1,4); one=con(1); T=con(1,0,1); Ti=con(1,0,-1); q3=con(Q(3,4)); q1=con(Q(1,4)); hf=arb(1)/2
    f1=one+e2*(q3+q1*T+H1+Hs); f2=one+e2*(q3+q1*Ti+H2+Hs2); fp1=one+e2*(q3-q1*T+dh+(one-T)*Bs); fp2=one+e2*(q3-q1*Ti+dhb+(one-Ti)*Bs)
    def div(x):   # exact quotient by (1-T): x_i=q_i-q_{i-1}
        o=[]
        for c in x.a:
            if c is None or not c.d: o.append(None); continue
            assert c.r==0; lo,hi=min(c.d),max(c.d); s=arb(0); d={}
            for i in range(lo,hi+1): s=s+lau(c,i); d[i]=s
            assert d[hi].contains(0) and up(d[hi])<1e-60,up(d[hi]); d.pop(hi); o.append(lC(d))
        return S(o)
    R=one+e2*(con(Q(1,2))+div(H1-T*H2)); VR=div(fp1-R)       # (1/4+3/4 ... ) see note: (3/4+T/4-3T/4-1/4)/(1-T)=1/2, Hs cancels
    QQ=f1*f2; VQ=fp1*f2; z2=(f1*f1*Ti+f1*f2*2+T*f2*f2)*q1; Vz=fp1*(f1*Ti+f2)*hf; XW=O.sqrt(QQ); iQ=O.inv(QQ); iX=O.inv(XW); VX=VQ*iX*hf
    ys=z2*iQ; Vys=Vz*iQ-z2*iQ*iQ*VQ; N1=QQ-e*e+e*e*ys; VN1=VQ+e*e*Vys; N2=(XW+e)*(XW+e)+e*e*ys; VN2=(XW+e)*VX*2+e*e*Vys
    i1=O.inv(N1); i2=O.inv(N2); UK=(O.ln(N1)-O.ln(N2))*hf; VUK=(VN1*i1-VN2*i2)*hf
    Om=(XW+e)*iQ*i1*(-2); VOm=(VX*iQ*i1-(XW+e)*(VQ*iQ*iQ*i1+iQ*i1*i1*VN1))*(-2); AK=R*R*Om; VAK=R*VR*Om*2+R*R*VOm
    kK=(O.ln(N1)-O.ln(QQ))*hf; s4=kK+(O.ln(fp1)+O.ln(fp2))*hf-e2*hf
    u,al,kap=val('u'),val('al'),val('kap'); e3=con(1,6); yS=con(Q(1,2))-q1*(T+Ti)
    U=e3*u-e; FF=O.exp(U*2); th_=O.exp(e*(-2))*(one+e3*tau); iR=O.inv(R); mi=FF*O.exp(e2*(con(Q(1,2))+kap)*(-2)); sgm=one-e*fr(Q(16,5))
    s5=sgm*((one+e3*tau)*O.exp(e3*u*(-2))-one-e3*e*FF*yS*al*al*th_*iR*iR)-e3*yS*Xs*Xs*mi*iR*iR
    sh=lambda x,k:S(x.a[2*k:]+[None]*(2*k)); vchi=ser(lambda n:v1('chi',n))
    r={'S1':vchi-con(1,1)*Xs*hf,'S2':al-AK,'S2v':ser(lambda n:v1('al',n))-VAK,'S3':u-sh(UK+e,3),'S3v':ser(lambda n:v1('u',n))-sh(VUK-e*hf,3),'S4':kap-sh(s4,2),'S5':sh(s5,3)}
    return {k:[c or C() for c in x.a] for k,x in r.items()}
def symd(l): d={0:l[0]}; [d.update({m:c,-m:c}) for m,c in enumerate(l) if m]; return d
def step(sts,n):
    N=1+n//4; sts=sts+[dict(chi=hzero(N),al=hzero(N),bs=hzero(N),k=hzero(N),v=hzero(N),H=[arb(0)]*(N+1),E=[arb(0)]*(N+1),be=[arb(0)]*(N+1),X=[arb(0)]*(N+1),Bs=[arb(0)]*(N+1),tau=arb(0))]
    r=evaluate(sts,n+7); g={k:v[n] for k,v in r.items() if k[:3]!='low'}
    r1,r2,r3,r4,r5=[fromC(g['r%d'%i],N) for i in range(1,6)]; one=arb(1); neg=lambda f:[p*(-1) for p in f]; zb=[arb(0)]*(N+1)
    c0=toC([Gp*A]); sig=[C({0:P1})]; s0=C({}); d={}; cacc(d,Yf,c0); s0=C(d)
    for k in range(N): d={}; cacc(d,sig[-1],C({i:p*(-1/Lam) for i,p in s0.d.items()})); sig.append(C(d).cut())
    def mulc(a,b): d={}; cacc(d,a,b); return C(d).cut()
    chs=[mulc(c0,x) for x in sig]
    def chial(q1,q2,ba): # chi, alpha for sources
        ch=solve(q1,3,zb,ell2); al=solve([a+c*(12*lam) for a,c in zip(q2,ch)],3,ba); return ch,al
    ba=[-lau(g['S2'],m) for m in range(N+1)]; base=chial(neg(r1),neg(r2),ba); un=[]
    for k in range(N+1): un.append(chial([p*(-lam*(k+2)) for p in fromC(chs[k],N)],[p*12 for p in fromC(chs[k],N)],zb))
    for k in range(N+1): un.append(chial(fromC(sig[k],N),hzero(N),zb))
    D=lambda f,m:f[m].derivative()(one); M=arb_mat([[D(u[0],m) for u in un] for m in range(N+1)]+[[D(u[1],m) for u in un] for m in range(N+1)])
    b=arb_mat([[-lau(g['S1'],m)-D(base[0],m)] for m in range(N+1)]+[[-lau(g['S2v'],m)-D(base[1],m)] for m in range(N+1)]); x=M.solve(b); x=[x[i,0].mid() for i in range(2*N+2)]
    E,be=x[:N+1],x[N+1:]; ch,al=chial([p+sum((fromC(chs[k],N)[m]*(-lam*(k+2)*E[k])+fromC(sig[k],N)[m]*be[k] for k in range(N+1)),0*X) for m,p in enumerate(neg(r1))],
        [p+sum((fromC(chs[k],N)[m]*(12*E[k]) for k in range(N+1)),0*X) for m,p in enumerate(neg(r2))],ba)
    ch=rnd(ch,1); al=rnd(al,0); bs=rnd(solve(neg(r3),2,zb),1); Bs=[D(bs,m) for m in range(N+1)]; Hs=Hstar(Bs)
    B_=lambda i:Bs[abs(i)] if abs(i)<=N else arb(0)
    yB=[B_(m)-(B_(m-1)+B_(m+1))/2 for m in range(N+1)]   # 2yB*, 2y=1-(T+1/T)/2
    k_=rnd(solve([p*(-one/2) for p in r4],0,[yB[m]-lau(g['S4'],m) for m in range(N+1)]),0)
    # row 5: 12(int beta' + lam^2 A y chi')(s0)
    dB=[0*X]*(N+1); yc=fromC(mulc(Yf,toC(ch)),N); 
    for k in range(N+1):
        t=fromC(mulc(s0,sig[k]),N); dB=[a+c*(be[k]/(k+1)) for a,c in zip(dB,t)]
    dB=[a+c*(ell2*A) for a,c in zip(dB,yc)]; rb=fromC(cadd(Vf(bs,0),Vf(bs,1)),N)
    hs=lambda i:Hs.get(i,arb(0)); v=solve([-r5[m]+k_[m]*6+dB[m]*12-rb[m] for m in range(N+1)],1,[(hs(m)+hs(-m))/2-lau(g['S3'],m) for m in range(N+1)]); v=rnd(v,0)
    # (S3') coefficient of T^m, m>=0
    Gs=[(-lau(g['S3v'],m)-D(v,m)+(B_(m)-B_(m-1))/2-hs(m)*3/4-hs(-m)/4)*4/3 for m in range(N+1)]; H=[(Gs[0]/2).mid()]+[c.mid() for c in Gs[1:]]
    uS=[v[m](one)+(H[m]/2 if m else H[0]) for m in range(N+1)]; q5=[lau(g['S5'],m)-2*uS[m] for m in range(N+1)]; tau=-(q5[0]+2*sum(q5[1:],arb(0))); tau=tau.mid()
    # 2 y X0 X' = tau-2u+rS5 =: p symmetric, p(1)=0 ; y=-(T+1/T-2)/4
    p=[q5[0]+tau]+q5[1:]; X0=sts[0]['X'][0]; Xn=[arb(0)]*(N+2)
    # -(X0/2)(X_{m-1}+X_{m+1}-2X_m)=p_m
    for m in range(N,0,-1): Xn[m-1]=-2*p[m]/X0+2*Xn[m]-(Xn[m+1] if m+1<=N+1 else 0)
    sts[n]=dict(chi=ch,al=al,bs=bs,k=k_,v=v,H=H,E=E,be=be,X=[c.mid() for c in Xn[:N+1]],Bs=Bs,tau=tau); return sts
def ser_out(sts):
    s=lambda c:(str(c.mid().str(110,radius=False)),str(c.rad().str(5,radius=False)))
    return sts
if __name__=="__main__":
    q=int(sys.argv[1]); t0=time.time(); sts=[state0()]
    r=evaluate(sts,7); print('order 0 rows:',{k:('%.0e'%(v[0].n()+v[0].r) if k[:3]!='low' else '%.0e'%v) for k,v in r.items()},'%.0fs'%(time.time()-t0),flush=True)
    for n in range(1,q+1):
        sts=step(sts,n); s=sts[n]; f=lambda l:' '.join('%.4g'%(pn(p)) for p in l)
        print(n,'%.0fs'%(time.time()-t0),'chi',f(s['chi']),'| v',f(s['v']),'| tau %.6g X %s'%(float(s['tau']),' '.join('%.4g'%float(c) for c in s['X'])),flush=True)
        out=[{k:([[ (c.mid().str(105,radius=False),c.rad().str(5,radius=False)) for c in p.coeffs()] for p in w] if k in('chi','al','bs','k','v') else w and ([c.str(105) for c in w] if isinstance(w,list) else w.str(105))) for k,w in s.items()} for s in sts]
    r=evaluate(sts,q+7); print('final %.0fs'%(time.time()-t0)); res={}
    for k,v in r.items():
        if k[:3]=='low': print(k,'%.0e'%v); continue
        res[k]=[c.n()+c.r for c in v[:q+1]]; print(k,' '.join('%.0e'%x for x in res[k]))
    json.dump(dict(state=out,res=res),open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'second_state%d.json'%q),'w'))
