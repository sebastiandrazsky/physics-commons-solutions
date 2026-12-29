# COMPUTED (ball arithmetic). Profile constants of sharper_range.md, Section 3. Every number is a bound; every assertion is an inequality checked in balls.
# usage: range_prof.py     writes facts.json, which range.py reads
import sys,os,json,types
_src=open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'prof.py')).read()
assert _src.count("ctx.prec = 200")==1 and _src.count("range(180)")==2
prof=types.ModuleType('prof'); prof.__file__='prof.py'; exec(_src.replace("ctx.prec = 200","ctx.prec = 700").replace("range(180)","range(640)"),prof.__dict__)   # the same program with 700 bits
sys.modules['prof']=prof
from prof import arb,A,lam,t,g,KG,rs,Ms,Gd,tail,Mf
from flint import arb_poly,ctx
ctx.prec=260
def up(x): return x.abs_upper()
def Mx(L):
    m=arb(0)
    for x in L:
        x=up(x)
        if not x<=m: m=x
    return m
def Mn(L):
    m=None
    for x in L:
        x=x.lower()
        if m is None or x<m: m=x
    return m
R1=A("1.1")
SG=lambda p,sh:up(sum((abs(g[k])*A(k+sh)**p*R1**(k+sh) for k in range(KG)),arb(0))+tail*A(KG+sh)**p*R1**sh)   # sum |G_k|(k+sh)^p rho_1^(k+sh)
def supabs(c,N=4000,sh=0):   # sup over [0,1] of |sum c_k x^k| (c list of balls), N intervals, mean value form
    P=arb_poly(c); D=P.derivative(); r=[]
    for i in range(N):
        x=A(2*i+1)/(2*N); h=arb(0,A(1)/(2*N)); r.append(up(P(x))+up(D(x+h))*A(1)/(2*N))
    return Mx(r)
def logd(c,p): return [x*A(k)**p if p else x for k,x in enumerate(c)]   # (rho d/d rho)^p
def phi(b,x,K=70):      # Phi_b(t x), derivative in x; |x|<=1
    s=arb(0);d=arb(0);u=arb(1);tx=t*x
    for k in range(K):
        s+=u
        if k<K-1: d+=(k+1)*(-u*t/((k+1)*(b+k)))
        u=-u*tx/((k+1)*(b+k))
    e=arb(0,A("1e-60")); assert up(u)*4*K<A("1e-60"); return s+e,d+e
def facts():
    o={}
    # (P2') J_n, I_n, a_1, a_2 for n<=NN: integrals of polynomials, termwise
    NN=30; ctx.prec=700; m=arb_poly([arb(0),arb(0)]+[x/Ms for x in g]); G=arb_poly(g); err=arb(0,A("1e-60"))   # the tail of G, <1e-120, changes the integrals by less (|m|<=1)
    I0=lambda P:sum((P[k]/(A(k)+A("2.5")) for k in range(P.degree()+1)),arb(0))+err
    mn=arb_poly([1]); J,I,D=[],[],[]
    for n in range(NN+1):
        b=A(2*n)+A("2.5"); ph=[arb(1)]
        for k in range(60): ph.append(-ph[-1]*t/((k+1)*(b+k)))
        ph=arb_poly(ph); Jn,In=I0(mn),I0(mn*G); a2,a1=I0(mn*ph)/Jn,I0(mn*G*ph)/In
        J.append(Jn*A(n+1).sqrt()); I.append(In*A(n+1).sqrt()); D.append((n+2)*a1-(n+1)*(a2 if n else 0)); mn=mn*m
    ctx.prec=260
    # n>NN: |x-rho_*|<=w/sqrt(n+1), w=0.3, inside |x-rho_*|<=0.0531; m>=1-c xi^2, Bernoulli
    w=A("0.3"); h=w/A(NN+2).sqrt(); N=200
    M2s=Mx([prof.M2(rs-h+(A(i).union(A(i+1)))*2*h/N)/Ms/2 for i in range(N)]); x0=(rs-h).lower(); bn=(rs-h)**A("1.5")*2*w*(1-M2s*w*w/3); assert M2s*w*w<1
    Gm=Gd(rs+h,0)          # G decreases (Lemma 3.1)
    o['j0']=Mn(J+[bn]); o['i0']=Mn(I+[bn*Gm]); o['cD']=Mn(D+[1-t/(2*A(NN+1)+A("2.5"))])
    # c_3: sup_n sqrt(n+1) n int_0^1 (1/2) ln^2(x/rho_*) q^(n-1) dx,  q=1-2.9 xi^2 (n<=300 by upper sums; n>300 analytic)
    N=1500; L=[]; xs=[]
    for i in range(N):
        x=(A(i)/N).union(A(i+1)/N)
        if i==0: v=A(1)/N*((A(1)/N/rs).log()**2-2*(A(1)/N/rs).log()+2)/2     # int_0^(1/N) of ln^2/2
        else: v=((x/rs).log()**2)/2/N
        xs.append((up(v),up(1-A("2.9")*(x-rs)**2)))
    for n in range(1,301): L.append(A(n+1).sqrt()*n*sum((v*q**(n-1) for v,q in xs),arb(0)))
    n=A(301); xq=A("0.25"); c1=((rs/xq).log()/(rs-xq))**2/2; q0=1-A("2.9")*(rs-xq)**2; I01=xq*((xq/rs).log()**2-2*(xq/rs).log()+2)/2
    tl=c1*(A(1)+1/n).sqrt()*(n/(n-1))**A("1.5")*A.__call__(arb.pi()).sqrt()/2*A("2.9")**A("-1.5")+I01*n*(n+1).sqrt()*q0**(n-1)
    assert (1/n+1/(2*(n+1)))+q0.log()<0      # n sqrt(n+1) q0^(n-1) decreases for n>=301
    o['c3']=Mx(L+[tl]); 
    LG=[A(n+1).sqrt()*n*sum((v*up(Gd((A(i)/N).union(A(i+1)/N),0))*q**(n-1) for i,(v,q) in enumerate(xs)),arb(0)) for n in range(1,301)]   # the same with the factor G
    G1=up(Gd(xq,0)); G0=up(Gd(A(0),0)); o['c3G']=Mx(LG+[c1*(1+1/n).sqrt()*(n/(n-1))**A("1.5")*arb.pi().sqrt()/2*A("2.9")**A("-1.5")*G1+I01*G0*n*(n+1).sqrt()*q0**(n-1)])
    # The power series below are cut 91 terms after the degree of the source; the part left out is below 1e-150 (ratios t/((k+1)(k+2n+5/2))).
    # S_beta, S_E: sup over [rho_b,1] of V for the sources m^n and (n+2) lam A G m^n (A=5/(2 lam)), with chi(1)=0, regular at 0
    ctx.prec=700; N2=20; aA=A(5)/(2*lam); Gp=arb_poly([x/Ms for x in g]); Gn=arb_poly([1]); SB,SE=[],[]; ng=1000; RB=A("0.005"); E=[RB*((1/RB).log()*k/ng).exp() for k in range(ng)]+[A(1)]
    for n in range(N2+1):
        b=A(2*n)+A("2.5"); out=[]; F1,F2=A(n+1).sqrt(),1/A(n+1).sqrt()
        for src,fac in((Gn,F1),(Gn*arb_poly(g)*((n+2)*lam*aA),F2)):
            K=src.degree()+1+90; p=[arb(0)]; h=[arb(1)]
            for k in range(K):
                c=4*(k+1)*(k+b); p.append(((src[k] if k<=src.degree() else 0)-lam**2*p[k])/c); h.append(-lam**2*h[k]/c)
            r=sum(p,arb(0))/sum(h,arb(0)); f=arb_poly([x-r*y for x,y in zip(p,h)]); df=f.derivative(); best=[]
            for k in range(ng):       # V=x^(2n+1) g'(x) at the midpoint; V'=src x^(2n)/4-3V/(2x)-t chi on the cell
                x=(E[k]+E[k+1])/2; hw=(E[k+1]-E[k])/2; X=E[k].union(E[k+1]); a1=2*n+1
                best.append((x**a1*df(x),None,hw,up(Mf(X)/Ms)**n*((n+2)*lam*aA*up(Gd(X,0)) if fac is F2 else 1)/4,None,X))
            # global bootstrap: M=sup|V| satisfies |V|<=|v0|+hw|V'|, |V'|<=|s0|+(3/2x)M+t C, C=sup|chi|<=ln(1/rho_b) M
            Mb=Mx([v[0] for v in best])*A("1.2")+A("1e-6")
            for _ in range(40):
                nb=Mx([up(v[0])+v[2]*(up(v[3])+(A("1.5")/v[5].lower()+t*(1/RB).log())*Mb) for v in best])
                if nb<=Mb and _>12: break
                Mb=nb*A("1.0001")
            kapp=Mx([v[2]*(A("1.5")/v[5].lower()+t*(1/RB).log()) for v in best]); assert kapp<1 and nb<=Mb     # M is finite, so M<=nb(M) and nb(Mb)<=Mb give M<=Mb
            out.append(up(Mb*fac))
        SB.append(out[0]); SE.append(out[1]); Gn=Gn*Gp
    ctx.prec=260; o['SBi'],o['SEi']=SB,SE
    kt=1/(1-t/(2*N2+3)); n=A(N2+1); x0=A("0.25"); q1=1-3*(rs-x0)**2; assert 1/(2*(n+1))+q1.log()<0
    o['SBt']=kt/4*A("1.8"); o['SEt']=kt/4*(n+2)/(n+1)*lam*aA*(A("1.05")*(1+1/n).sqrt()*up(Gd(x0,0))+(n+1).sqrt()*x0*G0*q1**n)
    # kernels of Lemma 7.2'
    kV,ke,RB=[],[],A("0.005"); I1=9
    for i in range(I1+1):
        b=A(2*i)+A("2.5"); N=2500; lr=(1/RB).log()/N; a=1-b; p1,dp1=phi(b,A(1)); q1,dq1=phi(2-b,A(1)); r=q1/p1; w=p1*(a*q1+dq1-r*dp1)
        E=[RB*(lr*k).exp() for k in range(N)]+[A(1)];
        X=[E[k].union(E[k+1]) for k in range(N)]; W=[E[k+1]-E[k] for k in range(N)]; T=[]; lo=[]
        def ev(x):
            p,dp=phi(b,x); q,dq=phi(2-b,x); xa=x**a; return p,dp,xa*q-r*p,a*xa/x*q+xa*dq-r*dp
        for k in range(N):         # midpoint values plus (half width) times a bound of the derivative; (x^b f')'=-t x^(b-1) f for f=phi,psi, b=2i+5/2
            x=X[k]; hw=W[k]/2; p,dp,s0,ds=ev(x); c=E[k]+hw; pc,dpc,sc,dsc=ev(c)
            T.append((x,up(up(pc)+hw*up(dp)),up(up(dpc)+hw*up((-t*p-b*dp)/x)),up(up(sc)+hw*up(ds)),up(up(dsc)+hw*up((-t*s0-b*ds)/x))))
            lo.append(up(up(c**b*dsc/w)+hw*up(t*x**(b-1)*s0/w)))
        # t<x: |K|<=(t/x)^(3/2) lo(x) |phi(t)|, lo=x^b |psi'(x)/w|; t>x: |K|<=hi(x) |psi(t)| t^(3/2)
        hi=[up(x**(2*i+1)*dp/w) for x,p,dp,s,ds in T]
        sp=[up(p) for x,p,dp,s,ds in T]; ss=[up(s*x**A("1.5")) for x,p,dp,s,ds in T]
        mp=[];z=up(phi(b,arb(0).union(RB))[0])
        for v in sp: z=v if not v<=z else z; mp.append(z)
        ms=[0]*N;z=arb(0)
        for k in range(N-1,-1,-1):
            z=ss[k] if not ss[k]<=z else z; ms[k]=z
        kV.append(Mx([z for k in range(N) for z in(lo[k]*mp[k],hi[k]*ms[k])]))
        C1=[];z=A("0.4")*RB**A("2.5")*up(phi(b,arb(0).union(RB))[1])
        for k,(x,p,dp,s,ds) in enumerate(T): z=z+up(dp)*x.upper()**A("1.5")*W[k]; C1.append(up(z))
        C2=[0]*N;z=arb(0)
        for k in range(N-1,-1,-1): z=z+up(T[k][4])*X[k].upper()**A("1.5")*W[k]; C2[k]=up(z)
        ke.append(Mx([up(lo[k]*X[k].lower()**A("-1.5"))*C1[k]+hi[k]*C2[k] for k in range(N)]))
    o['kVi']=kV; o['kei']=ke
    n=2*(I1+1)+1; o['kVt']=1/(1-t/n); o['ket']=t/n/(1-t/n)
    # suprema on [0,1]
    G2=[arb(0),arb(0)]+[x/Ms for x in g]
    o['F2'],o['F3']=supabs(logd(G2,2)),supabs(logd(G2,3)); o['K4']=SG(4,2)/Ms; o['G1']=supabs(logd(g,1)); o['KG2']=SG(2,0); o['K1T']=SG(2,1)/Ms
    o['CG'],o['CG1']=SG(0,0),SG(1,0)
    return o
if __name__=="__main__":
    o=facts(); e=A("1e-20"); s=lambda k,x:((x*(1-e)).lower() if k in('j0','i0','cD') else (x*(1+e)).upper()).str(30,radius=False)
    json.dump({k:([s(k,y) for y in x] if isinstance(x,list) else s(k,x)) for k,x in o.items()},open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'facts.json'),'w'),indent=0)
    for k,v in o.items(): print(k,[x.str(4,radius=False) for x in v] if isinstance(v,list) else v.str(6,radius=False))
