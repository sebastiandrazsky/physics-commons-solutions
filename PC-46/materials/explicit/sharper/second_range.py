# Second evaluation, part 2: the conditions of sharper_range.md for a/M=1 in ball arithmetic, written from the formulas of the text.
# usage: second_range.py      needs second_state9.json (second_state.py 9). Shared with range_check.py: the rows (rows.py, range_rows.py) and the
# printed bounds of the profile constants (range_prof.out), which are compared here with values on grids (TEST). Its own start state, its own majorants.
import sys,os,json
from fractions import Fraction as Q
_h=os.path.dirname(os.path.abspath(__file__))
from flint import arb,arb_poly,arb_series,ctx
import second_state as st, range_rows as rows2
ctx.prec=500; a_=arb
P=dict(FI='1.0001',hBsmall='0',nu='1e-8',nu1='1e-5',R0='3e10',c0='2.5e-7',ck='1e-10',hp='4e4',hc='1e8',j0='0.102266',i0='0.201826',cD='0.430854',F2='17.45',F3='95.96',K4='1.95e5',c3='1.0453',c3G='9.168',kV='11.64',ke='3.05',Sb='0.558',SE='6.04',sG='5.341',big='1',CSf='1',res='0',q='9')
def run(**kw):
    p=dict(P); p.update(kw); f=lambda k:a_(p[k]); lg=lambda x: float(x.abs_upper().log().mid()/a_(10).log().mid()) if x.abs_upper()>0 else -999
    lam,A,t,Ms,rs,Lam=st.lam,st.A,st.th,st.Ms,st.rs,st.Lam; l2=lam*lam; nu,nu1,R0=f('nu'),f('nu1'),f('R0'); r1=a_(11)/10; rb=a_('0.005'); e0=nu*nu; rA=a_('1e-4'); r0=a_('1e-20'); c0=f('c0'); ck=f('ck'); hp,hc=f('hp'),f('hc'); q=int(p['q'])
    s2=a_(2).sqrt(); Z=4*rb*rb*R0; T5=a_('1.001')*4*s2*R0; T3=T5/2; t5=a_('1.001')*64*s2/R0; Y=(a_('1.01')*T5+r1)/2; Zb=a_('1.02')*T5; ew=a_('1.02')*t5/rb; eD=a_('6.1')*ew/rb; eB=a_('6.3')*t5/rb.sqrt(); ell=(1/rb).log(); cN=a_('1.13')*ell+a_('1.1'); cV=a_('2.32')*ell+a_('3.5'); ZWs=a_('4e11'); g0=a_('3.18')
    Gk=st.Gk[:70]; GP=arb_poly(Gk); sm=lambda w,s:sum((abs(g)*w(k)*r1**(k+s) for k,g in enumerate(Gk)),a_(0)); CG=sm(lambda k:1,0); CGp=sm(lambda k:k,0); KG2=sm(lambda k:k*k,0); K1p=sm(lambda k:(k+1)**2,1)/Ms   # K_1 of [E 5.1]
    CNs=a_('4.8')*sm(lambda k:k+3,2)/Ms+3*rA/(A*Ms); AG0=A*Gk[0]; AGs=A*GP(rs); cA=a_('1.02')/AGs; cond={}
    S=load(q); bign=f('big')
    # ---- norms of the state, order by order: zone=(bound of |zeta^2|, |zetabar^2|)
    def nf(F,z,kind):
        o=a_(0)
        for m,g in enumerate(F):
            for i,c in enumerate(g):
                w=abs(c)*r1**i
                if m==0: o+=w*(1 if kind=='v' else i)
                else: o+=w*(z[0]**m+z[1]**m) if kind=='v' else w*((i+2*m)*z[0]**m+i*z[1]**m) if kind=='V' else w*(i*z[0]**m+(i+2*m)*z[1]**m)
        return o
    PA,CO,BA='P','C','B'; zz={PA:(t5,Zb),CO:(Z,Z),BA:(a_(2),a_(2))}; yn={PA:Y,CO:(Z+r1)/2,BA:(2+r1)/2}; N1=len(S)
    tab={z:{(k,j):[nf(s[k],zz[z],j)*bign for s in S] for k in('chi','al','b','kap','u') for j in 'vVW'} for z in(PA,CO,BA)}
    if True:         # paths, order 0: sup over real x
        d0G=a_('1e-6')   # change of G along |rho-x|<=1e-7 x, |rho G'|<=5.35, K_{G,2}<=999: below 1e-6
        k12=12*lam*A; tb=tab[PA]; GG,GV=Gk[0]+d0G,f('sG')+a_('1e-4')
        for k,v in ((('chi','v'),A*GG),(('chi','V'),A*GV),(('chi','W'),A*GV),(('al','v'),k12*(a_('0.101')+GG/l2)+2),(('al','V'),k12*(a_('0.101')+GV/l2)),(('al','W'),k12*(a_('0.101')+GV/l2))): tb[k][0]=v*bign
    ev=lambda l,x:sum((c*x**n for n,c in enumerate(l)),a_(0)); K=max(len(s['E']) for s in S); ge=lambda s,k,i:abs(s[k][i])*bign if i<len(s[k]) else a_(0)
    # ---- (D1), path (D2),(D3), eps
    cond['D1']=[T5*a_('1.02')/ZWs,nu/nu1]
    D0=[s['chi'][0] for s in S[1:]]; n0=lambda w:sum((nu**(n+1)*sum((abs(c)*w(i)*r1**i for i,c in enumerate(g)),a_(0)) for n,g in enumerate(D0)),a_(0)); D0n=n0(lambda i:1)
    DTn=lambda pw:sum((nu**n*sum((abs(c)*r1**i*((i+2)**pw*t5**m+(i+2+2*m)**pw*Zb**m) for m,g in enumerate(s['chi']) if m for i,c in enumerate(g)),a_(0)) for n,s in enumerate(S) if n),a_(0))
    at=lambda w:sum((nu**(n+1)*abs(sum((c*w(i)*rs**i for i,c in enumerate(g)),a_(0))) for n,g in enumerate(D0)),a_(0))
    h0,h1=at(lambda i:1)/AGs,at(lambda i:i+2)/AGs; H0,HT=a_('1.67')*D0n/AGs,a_('1.67')*DTn(0)/AGs; q2=2*a_('1.02')**2*t5/rs
    m1=lambda x:(45*x*x+q2+a_('1.01')*(h1+55*H0*x+6*HT))/g0; m2=lambda x:4*x*x+q2+a_('1.01')*(h0+a_('1.1')*h1*x+55*H0*x*x+a_('1.1')*HT)
    x=a_(0)
    for _ in range(60): x=(m1(x).max(m2(x))).mid()
    x=(x*a_('1.0000001')).mid(); cond['D2']=[m1(x)/x,m2(x)/x]; ep=x+ck; cond['D3']=[4*(100*ep+2000/R0+60*cA*rA+70*(H0+HT)+2*h1)]
    F2,F3,K4=f('F2'),f('F3'),f('K4'); sup=lambda w:sum((nu**(n+1)*supab(g,w) for n,g in enumerate(D0)),a_(0))
    e2=a_('1.01')*(F3*ep+K4*ep*ep/2)+a_('3.5')*ep*(F2+F3*ep+K4*ep*ep)+a_('3.06')*t5*K1p+a_('1.05')/(A*Ms)*(sup(lambda i:(i+2)**2)*1+n0(lambda i:(i+2)**3)*r1**2*(ep+3*t5)+8*r1**2*DTn(2))+10*r0*hp/(A*Ms)
    ec=A*(a_('1.001')*f('sG')*ep+KG2*ep*ep/2)+sup(lambda i:1)+a_('1.01')*n0(lambda i:i)*ep+DTn(0)+r0*hp; cX=AG0+ec
    w32=lambda k:a_(1+k)**(a_(3)/2)
    rL=sum((nu**n*sum((((k+1)*ge(s,'E',k)+ge(s,'be',k))*R0**k*w32(k) for k in range(K)),a_(0)) for n,s in enumerate(S)),a_(0))+2*r0*hp
    rS=Y/Lam*sum((nu**n*sum((k*(k+1)*(ge(s,'E',k)+ge(s,'be',k))*R0**(k-1)*w32(k) for k in range(1,K)),a_(0)) for n,s in enumerate(S)),a_(0))+Y/Lam/R0*2*r0*hp
    cln=(1/rs**2).max(((rs/rb).log()/(rs-rb))**2); e3=cln*e2/2; cc=(a_('5.35')+0)
    cond['C2']=[ep/a_('1e-6'),5*ep/(rb/1000),eD*ell/a_('0.005'),100/(R0*Z)/ep,a_('1e6')/Z]; cond['C6']=[e3*10]; CNs=CNs+a_('4.8')/(A*Ms)*(n0(lambda i:i+3)*r1**2+3*r1**2*DTn(1)); cond['C7']=[16*ck*(CNs+1)]
    # ---- majorants
    maxz=[0.0]
    class Mj:
        __slots__=('v',)
        def __init__(s,v): s.v=v
        def __add__(s,o): return Mj(s.v+(o.v if isinstance(o,Mj) else abs(o)))
        __radd__=__sub__=__rsub__=__add__
        def __mul__(s,o): return Mj(s.v*(o.v if isinstance(o,Mj) else abs(o)))
        __rmul__=__mul__
        def __neg__(s): return s
        def __pow__(s,k):
            r=s.v
            for _ in range(k-1): r=r*s.v
            return Mj(r)
    class Op:
        def c(s,x): return Mj(arb_series([a_(abs(x.numerator))/x.denominator if isinstance(x,Q) else a_(abs(x))]))
        def z(s,x): z=x.v-1; assert z[0]>-1e-90 and z[0]<a_('0.5'),('(C13) size',z[0]); maxz[0]=max(maxz[0],float(z[0].mid())); return z
        def exp(s,x): return Mj(x.v.exp())
        def expm1(s,x): return Mj(x.v.exp()-1)
        def inv(s,x): return Mj(1/(1-s.z(x)))
        def sqrt(s,x): return Mj(2-(1-s.z(x)).sqrt())
        def ln(s,x): return Mj(-((1-s.z(x)).log()))
    OP=Op(); W=lambda v:Mj(v if isinstance(v,arb_series) else arb_series([v]))
    def rowsI(z,at_,e,pr=False):
        pg={PA:a_('2.03')/rb,CO:2*Z,BA:a_(8)}[z]; at2={k:W(v) for k,v in at_.items()}
        V=lambda k:at2[k,'V']; B_=lambda k:at2[k,'W']; pg=W(pg)
        a=dict(e=W(e),rho=W(r1),y=W(yn[z]),tau=at2['tau'],**{k:at2[k] for k in('L1','Lp','B','Bp','J1','I2')},**{k:at2[k,'v'] for k in('chi','al','b','kap','u')})
        a['gr']=lambda g,h:pg*(V(g)*B_(h)+B_(g)*V(h)); a['fl']=lambda g:pg*(V(g)+B_(g)); a['rd']=lambda g:V(g)+B_(g)
        return [rows2.pressure(OP,a).v] if pr else [r.v for r in rows2.interior(OP,a)]
    def rowsS(at_,e):
        a={k:W(v) for k,v in at_.items()}; a.update(e=W(e),T=W(T5),Ti=W(t5),iw=W(a_('1.01')*t5),y=W(Y)); return [r.v for r in rows2.surface(OP,a,1)]
    KI,KS=(0,0,2,2,3),(0,0,3,3,2,3)
    # ---- state atoms as series in mu ; z zone ; laws by composition
    ser=lambda l:arb_series(l)
    def comp(z,c0_,cs,sn,nl): # c0 + sum_k cs[k](n) (sn/Lam)^k
        r=ser([c0_]); pw=ser([a_(1)])
        for k in range(K): r=r+ser([c for c in cs(k)])*pw; pw=pw*sn*(1/Lam)
        return r
    def atomsI(z,path_laws=None):
        a={k:ser(v) for k,v in tab[z].items()}; a['tau']=ser([abs(s['tau'])*bign for s in S]); sn=ser([(a_('1.1')*Lam*T5*bign if z==PA and n==0 else c*yn[z]) for n,c in enumerate(tab[z]['chi','v'])])
        a['L1']=comp(z,lam,lambda k:[ge(s,'E',k) for s in S],sn,0); a['Lp']=comp(z,lam,lambda k:[(k+1)*ge(s,'E',k) for s in S],sn,0); a['Bp']=comp(z,l2*A,lambda k:[ge(s,'be',k) for s in S],sn,0)
        a['I2']=comp(z,lam/2,lambda k:[ge(s,'E',k)/(k+2) for s in S],sn,0); a['B']=sn*comp(z,l2*A,lambda k:[ge(s,'be',k)/(k+1) for s in S],sn,0); a['J1']=a['B']*a_('1.2'); return a
    def J1ser(a):       # all orders of J_1 = sum_j binom(1/2,j) 2^j e^(2j-2) int B(ts)^j dt that^(1/2-j), that=exp(-2e)(1+e^3 tau)
        r=arb_series([a_(0)]); m=arb_series([0,1]); e=m*m; bi=a_(1); Bj=arb_series([a_(1)]); sq=(1-e**3*a['tau']).sqrt()
        for j in range(1,22): bi=bi*abs(a_(3)/2-j)/j; Bj=Bj*a['B']; r=r+Bj*bi*a_(2)**j*m**(4*(j-1))*((2*j-1)*e).exp()/sq**(2*j-1)
        return r
    def atomsS():
        z=(t5,T5); sy=lambda l,x:sum((abs(c)*bign*(x**m+t5**m if m else 1) for m,c in enumerate(l)),a_(0)); a={}
        for k,n in(('u','u'),('al','al'),('kap','kap')): a[k]=ser([nfS(s[n],z)*bign for s in S])
        a['X']=ser([sy(s['X'],T5) for s in S]); a['Bs']=ser([sy(s['Bs'],T5) for s in S]); a['tau']=ser([abs(s['tau'])*bign for s in S])
        Hz=lambda x,w:ser([sum((abs(c)*bign*(2*m+1 if w else 1)*x**m for m,c in enumerate(s['H'])),a_(0)) for s in S]); a['H1'],a['H2'],a['dh'],a['dhb']=Hz(t5,0),Hz(T5,0),Hz(t5,1),Hz(T5,1)
        hs=lambda sg:ser([sum((abs(c)*bign*(T5**(sg*i) if sg*i>0 else t5**(-sg*i)) for i,c in st.Hstar(s['Bs']).items()),a_(0)) for s in S]); a['Hs'],a['Hs2']=hs(1),hs(-1); return a
    def nfS(F,z): # rho=1
        return sum((sum((abs(c) for c in g),a_(0))*(z[0]**m+z[1]**m if m else 1) for m,g in enumerate(F)),a_(0))
    ctx.cap=81; aI={z:atomsI(z) for z in(PA,CO,BA)}; aS=atomsS(); num=lambda a,x:{k:sum((v[n]*x**n for n in range(min(81,v.length()) if hasattr(v,'length') else 81)),a_(0)) for k,v in a.items()}
    # ---- residual (Section 4.2, 4.3)
    wP=[a_(1),a_(1),a_('3e4'),a_('1e12'),a_('1e13')]; wC=[a_(100),a_(100),a_('1e6'),a_('1e12'),a_('1e13')]; wS=[a_(1),a_(1),R0,R0,a_('1e12'),R0]
    mu=arb_series([0,1]); n1={z:num(aI[z],nu1) for z in(PA,CO,BA)}; n1S=num(aS,nu1); tail=[]
    aJ={z:dict(aI[z],J1=J1ser(aI[z])) for z in(PA,CO)}; full=[(rowsI(z,aJ[z],mu*mu),rowsI(z,n1[z],arb_series([nu1**2])),KI,w,nm) for z,w,nm in((PA,wP,'path'),(CO,wC,'core'))]+[(rowsS(aS,mu*mu),rowsS(n1S,arb_series([nu1**2])),KS,wS,'S')]
    for M,M1,KK,w,nm in full:
        tail.append([(sum((m[n]*nu**(n-2*k) for n in range(2*k+q+1,81)),a_(0))+(nu/nu1)**(81-2*k)*m1_[0]/nu1**(2*k))/ww for m,m1_,k,ww in zip(M,M1,KK,w)])
    Xq=nfl(S[q]['X'],T5,t5)*bign; tS1=nu**(q+1)*Xq/2
    res=json.load(open(os.path.join(_h,'second_state9.json')))['res']; low=a_(0)
    for k,w in zip(('r1','r2','r3','r4','r5','S1','S2','S2v','S3','S3v','S4','S5'),wP+[a_(1)]+wS): low=low.max(sum((a_(res[k][n])*nu**n for n in range(1,q+1)),a_(0))/w)
    low=low+f('res')*nu**2; b0=low+tS1.max(max((y for t_ in tail for y in t_),key=lambda y:float(y.mid()) if y.mid()>1e-300 else 0))
    # ---- small terms: increments by convexity, series in e (orders n>k only)
    ctx.cap=11; ee=arb_series([0,1]); em2=(e0*10**4).min(a_('1e-9'))
    def smallM(fun,KK,at_,h,sc):
        up=lambda s:{k:v+s*h.get(k,a_(0)) for k,v in at_.items()}; o=[]
        A0,A1,B0,B1=fun(at_,ee),fun(up(sc),ee),fun(at_,arb_series([em2])),fun(up(sc),arb_series([em2]))
        for a0,a1,b0_,b1,k in zip(A0,A1,B0,B1,KK): o.append(sum(((a1[n]-a0[n])*e0**(n-k) for n in range(k+1,11)),a_(0))/sc+(e0/em2)**(11-k)*(b1[0]-b0_[0])/sc/em2**k)
        return o
    sc=a_('1e-60')
    def sizeM(fun,KK,at_): M,B=fun(at_,ee),fun(at_,arb_series([em2])); return [sum((m[n]*e0**(n-k) for n in range(k+1,11)),a_(0))+(e0/em2)**(11-k)*b[0]/em2**k for m,b,k in zip(M,B,KK)]
    # core constants (Lemma 7.1)
    def hyp(num_,b,x,w=lambda k:1):
        s=a_(0); u=a_(1)
        for k in range(120): s+=u*w(k); u=u*x/(num_+k)/(b+k)
        return s
    tr=t*r1; h72,h52=a_(7)/2,a_(5)/2; F1=hyp(2,h72,tr); F1p=hyp(1,h72,tr); F0=hyp(1,h52,tr); F0p=hyp(1,h52,tr,lambda k:k); F11=hyp(2,h72,t)
    C0=r1*(F1/8+F1p/10)+F11/8*(F0+F0p)/a_('0.0861'); cond['C8']=[24*C0/Z]; Cc=C0/(1-12*C0/(Z-r1)); Cm=hyp(2,h52,t)
    kV,ke,Sb,SE,c3,c3G,j0,i0,cD=[f(k) for k in('kV','ke','Sb','SE','c3','c3G','j0','i0','cD')]; X0=abs(S[0]['X'][0]); one=a_(1); a101=a_('1.01')
    # norm of chi in the core (state plus r0 h)
    pt={z:dict(n1[z]) for z in(PA,CO,BA)}; ptS=dict(n1S)
    # path law values: |f(s^)| <= sum |f_k| R^k (1+k)^{3/2}, |m^|<=1
    def lawp(a,x):
        g=lambda c0_,w:c0_+sum((x**n*sum((w(s,k)*R0**k*w32(k) for k in range(K)),a_(0)) for n,s in enumerate(S)),a_(0))
        a['L1']=g(lam,lambda s,k:ge(s,'E',k)); a['Lp']=g(lam,lambda s,k:(k+1)*ge(s,'E',k)); a['Bp']=g(l2*A,lambda s,k:ge(s,'be',k)); a['I2']=g(lam/2,lambda s,k:ge(s,'E',k)/(k+2))
        a['B']=Lam*R0*(l2*A*w32(1)+sum((x**n*sum((ge(s,'be',k)*R0**k*w32(k+1)/(k+1) for k in range(K)),a_(0)) for n,s in enumerate(S)),a_(0))); a['J1']=a['B']*a_('1.2')
    lawp(pt[PA],nu1)
    chc=lambda x:ev(tab[CO]['chi','v'],x); sat=lambda a,h,s:{k:v+s*h.get(k,a_(0)) for k,v in a.items()}
    keys=[]
    def hs(y):   # increments per atom from the vector y
        g6=6*y['G']; hP={('chi','v'):y['a1'],('chi','V'):y['v'],('chi','W'):y['b1'],('kap','v'):cN*y['Qk']+g6,'tau':y['d']}; hC={('chi',j):y['cchi'] for j in 'vVW'}; hC.update({('al',j):y['cal'] for j in 'vVW'}); hC.update({('b',j):y['cb']+g6 for j in 'vVW'}); hC.update({('u',j):y['cv']+g6 for j in 'vVW'}); hC['kap','v']=y['kc']+g6; hC['tau']=y['d']
        for k,Qn,g in(('al','Qa',a_(0)),('b','Qb',g6),('u','Qv',g6)): hP[k,'v'],hP[k,'V'],hP[k,'W']=cN*y[Qn]+g,a_('1.1')*y[Qn]+g,cV*y[Qn]+g
        hP.update(L1=a_('1.8')*y['E']+rS*y['a1'],Lp=a_('1.8')*y['E']+rS*y['a1'],Bp=a_('1.8')*y['B']+rS*y['a1'],I2=a_('1.8')*y['E']+rS*y['a1'],B=y['dBp']+rL*y['ya']); hP['J1']=a_('1.1')*hP['B']+y['d']/100
        hC.update(L1=y['E']+rS*y['cchi'],Lp=y['E']+rS*y['cchi'],Bp=y['B']+rS*y['cchi'],I2=y['E']+rS*y['cchi'],B=y['dBc']+rL*yn[CO]*y['cchi']); hC['J1']=a_('1.1')*hC['B']+y['d']/100
        hS=dict(u=y['G']/2+y['fv'],al=y['gS2'],kap=y['fk']+g6,X=y['X'],Bs=y['Vb'],tau=y['d'],H1=a_('0.51')*y['G'],H2=a_('1.51')*y['G'],dh=g6,dhb=g6,Hs=y['Hs'],Hs2=a101*t5*y['Hs']); return hP,hC,hS
    def qb(Sn,cF): return rb/4*(Sn+12/(Z-r1)*cF)+3*ep*cF
    def gs(y,b,atP,atC,atS):
        hP,hC,hS=hs(y); sP=smallM(lambda a,e:rowsI(PA,a,e),KI,atP,hP,sc); sC=smallM(lambda a,e:rowsI(CO,a,e),KI,atC,hC,sc); sS=smallM(rowsS,KS,atS,hS,sc)
        sP[0]+=y['a1']*(2*lam*rL+rL*rL+rS*(2*cX*(lam+rL)+1))+a_('3.6')*cX*rL*y['E']; sP[1]+=12*(rL*y['a1']+a_('1.8')*0+cX*rS*y['a1']); sP[4]+=12*rL*y['ya']
        cc_=chc(nu)+2*r0*hc; rLc=rL+2*r0*hc; sC[0]+=y['cchi']*(2*lam*rLc+rLc**2+rS*(2*cc_*(lam+rLc)+1))+2*cc_*rLc*y['E']; sC[1]+=12*(rLc*y['cchi']+cc_*rS*y['cchi']); sC[4]+=12*rLc*yn[CO]*y['cchi']
        return [b*w+s for w,s in zip(wP,sP)],[b*w+s for w,s in zip(wC,sC)],[b*w+s for w,s in zip(wS,sS)],(sP,sC,sS)
    def step(y,b,atP,atC,atS):
        gP,gC,gS,_=gs(y,b,atP,atC,atS); n={}; E,B=y['E'],y['B']; n['gS1']=b+nu*y['X']/2; n['gS2']=gS[0].max(gS[1]); cc_=chc(nu)+2*r0*hc
        p1=a_('1.8')*B+a_('3.6')*lam*cX*E; pc=B+2*lam*cc_*E; n['cchi']=Cc*(pc+gC[0]); v,a1,b1,a,bb,cx=y['v'],y['a1'],y['b1'],y['a'],y['b'],y['cchi']
        err=2*lam*E*(a_('1.8')*ec+(A*c3G+c3*ec)*e2)+c3*e2*B; e0b=5*ep*(l2*a1+p1+gP[0])+a101*eD*(v+b1); e1b=ep*(a_('2.7')*v+5*bb); cp=12*cx/(Z-r1)
        n['v']=a101*(Sb*B+SE*E+kV*((err+gP[0]+e0b)/4+a_('1.02')*rb/10*(pc+gC[0]+B+2*lam*cX*E+cp)+2*ep*cx)+ke*e1b+Cm*(2*(1+t)*ep*cx+(err+gP[0]+e0b)/4+t/5*e1b))
        n['a1']=2*ep*cx+a101*(v+e1b); n['b1']=(1+5*ep)*(2*a1+(1+2*ep)*v); n['a']=2*ep*cx+a101*ell*v+ell*e1b; n['b']=(1+5*ep)*(2*a+(1+2*ep)*v); n['ya']=a101*T3/4*((v+e1b)/3+2*ep*cx)
        SL=12*lam*a1+a_('21.6')*cX*E+gP[1]; SP=12*lam*cx+12*cc_*E+gC[1]; n['cal']=a_('1.1')*(gS[0]+SP); n['Qa']=gS[0]+SL+qb(SP,y['cal']); w=rb**(a_(3)/2)
        x2=gP[0]+5*ep*(l2*a1+p1+gP[0])+eB*(v+b1)+err+a_('0.4')*rb**2*rb.sqrt()*(pc+gC[0]+B+2*lam*cX*E+cp)
        xa=gP[1]+5*ep*SL+eB*(a_('1.1')+cV)*y['Qa']+12*(a_('1.8')*ec+(A*c3G+c3*ec)*e2)*E+a_('0.4')*rb**2*rb.sqrt()*(gC[1]+12*(cc_+cX)*E+12*y['cal']/(Z-r1))
        n['XX']=t/2*(4*n['gS1']+4*e1b+x2+8*w*ep*cx)+lam/12*(4*n['gS2']+xa+4*w*ep*y['cal']); n['E']=y['XX']/(lam*A*i0*cD); n['B']=(1+1/cD)*y['XX']/j0
        n['cb']=a_('1.1')*gC[2]; n['Qb']=gP[2]+qb(gC[2],y['cb']); n['Vb']=a_('1.1')*y['Qb']; n['Hs']=a_('2.05')*(1+T3)*y['Vb']; n['fk']=(1+T3)*y['Vb']+gS[4]
        n['kc']=a_('1.1')*(y['fk']+gC[3]); n['Qk']=y['fk']+gP[3]+qb(gC[3],y['kc']); n['dBp']=a_('3.6')*Lam*R0*B+l2*A*y['ya']; n['dBc']=Lam*R0*B/8+l2*A*yn[CO]*cx
        n['fv']=a_('0.51')*y['Hs']+gS[2]; Sc=6*y['kc']+12*y['dBc']+2*y['cb']+gC[4]; n['cv']=a_('1.1')*(y['fv']+Sc); n['Qv']=y['fv']+6*cN*y['Qk']+12*y['dBp']+(a_('1.1')+cV)*y['Qb']+gP[4]+qb(Sc,y['cv'])
        n['G']=a_(4)/3*((1+T3)*y['Vb']/2+a_('0.76')*y['Hs']+a_('1.1')*y['Qv']+gS[3]); n['d']=a101*y['G']+2*y['fv']+gS[5]; n['X']=a_('1.03')/X0*(a_('4.05')/R0+2*t5*ep)*(2*y['d']+gS[5]); return n
    ks=['gS1','gS2','cchi','v','a1','b1','a','b','ya','cal','Qa','XX','E','B','cb','Qb','Vb','Hs','fk','kc','Qk','dBp','dBc','fv','cv','Qv','G','d','X']; y={k:a_(1) for k in ks}
    ok4=False; FI=f('FI')
    for it in range(400):
        n={k:v*FI for k,v in step(y,one,pt[PA],pt[CO],ptS).items()}; ch=max(abs(float((n[k]/y[k]).mid())-1) for k in ks); y={k:v.abs_upper() for k,v in n.items()}
        if max(lg(v) for v in y.values())>60: break
        if ch<1e-12: ok4=True; break
    out={'it':it}
    if not ok4: cond['D4']=[a_(10)**9]; return cond,out,y
    y={k:v.mid() for k,v in y.items()}; n=step(y,one,pt[PA],pt[CO],ptS); cond['D4']=[n[k]/y[k] for k in ks]
    hP,hC,hS=hs(y)
    for j in 'vVW': hP['chi',j]=hp; hC['chi',j]=hc
    for k in('L1','Lp','Bp','I2'): hP[k]=hp; hC[k]=hc
    if p['hBsmall']=='0':   # Section 10: weight of B(s) and J_1
        for hh,yy,h in((hP,Y,hp),(hC,yn[CO],hc)): hh['B']=hh['B'].max(a_('1.2')*(l2*A*yy*h+3*Lam*R0*hp)+y['d']); hh['J1']=a_('1.1')*hh['B']+y['d']/100
    # (D12): atoms enlarged by 2 r0 h
    n=step(y,one,sat(pt[PA],hP,2*r0),sat(pt[CO],hC,2*r0),sat(ptS,hS,2*r0)); cond['D12']=[n[k]/y[k] for k in ks]
    gP,gC,gS,sm_=gs(y,one,pt[PA],pt[CO],ptS)
    # ---- (D5) tube, weight 0: a cruder version than Section 10: |y chi'| by its sup bound everywhere
    pcg=y['B']+2*lam*(chc(nu)+2*r0*hc)*y['E']+gC[0]; TT=a_('1.001')*R0; yt={k:y[k] for k in ks}; yt=dict(yt); tk=['v','a1','b1','a','b','ya','Qa','Qb','Qk','dBp','Qv']
    def stept(z):
        gt=gs(z,one,pt[PA],pt[CO],ptS)[0]; cx=y['cchi']; m=dict(z); pt_=y['B']+2*lam*cX*y['E']; v=z['v']; e0b=5*ep*(l2*z['a1']+pt_+gt[0])+a101*eD*(v+z['b1']); e1b=ep*(a_('2.7')*v+5*z['b']); s4=(pt_+gt[0]+e0b)/4
        m['v']=a101*(kV*(s4+a_('1.02')*rb/10*(pcg+12*cx/(Z-r1))+2*ep*cx)+ke*e1b+Cm*(2*(1+t)*ep*cx+s4+t/5*e1b)); m['a1']=2*ep*cx+a101*(v+e1b); m['b1']=(1+5*ep)*(2*z['a1']+(1+2*ep)*v); m['a']=2*ep*cx+a101*ell*v+ell*e1b; m['b']=(1+5*ep)*(2*z['a']+(1+2*ep)*v)
        m['ya']=a101*a_('0.27')*TT*z['a']; SP=12*lam*cx+12*(chc(nu)+2*r0*hc)*y['E']+gC[1]; m['Qa']=gS[0]+12*lam*z['a1']+12*cX*y['E']+gt[1]+qb(SP,y['cal']); m['Qb']=gt[2]+qb(gC[2],y['cb']); m['Qk']=y['fk']+gt[3]+qb(gC[3],y['kc'])
        m['dBp']=Lam*R0*y['B']+l2*A*z['ya']; m['Qv']=y['fv']+6*cN*z['Qk']+12*z['dBp']+(a_('1.1')+cV)*z['Qb']+gt[4]+qb(6*y['kc']+12*y['dBc']+2*y['cb']+gC[4],y['cv']); return m
    okt=False
    for it in range(400):
        m=stept(yt); m={k:(v*FI if k in tk else v) for k,v in m.items()}; ch=max(abs(float((m[k]/yt[k]).mid())-1) for k in tk); yt={k:v.abs_upper() for k,v in m.items()}
        if max(lg(v) for v in yt.values())>60: break
        if ch<1e-12: okt=True; break
    if not okt: cond['D5']=[a_(10)**9]; return cond,out,y
    yt={k:(v.mid() if k in tk else y[k]) for k,v in yt.items()}; m=stept(yt); cond['D5']=[m[k]/yt[k] for k in tk]
    hT=hs(yt)[0]; hY=dict(hs(y)[0]); CM=one; hY['B'],hY['J1']=hP['B'],hP['J1']
    for k in hT: CM=CM.max(hT[k]/hY[k])
    CL=l2*yt['a']+y['B']+2*lam*cX*y['E']+one; CS=204*(8*CM+CL/(10*hp)+1)*f('CSf'); cond['D6']=[y[k]/hp for k in('a','b','v')]+[20*(y['E']+y['B'])/hp,y['cchi']/hc]; cond['D7']=[5*c0*hp/Lam]
    # ---- frak B, (D8)
    aP,aC,aSS=sat(pt[PA],hP,2*c0),sat(pt[CO],hC,2*c0),sat(ptS,hS,2*c0); f3=lambda x,w:x/w; fB=[]
    for z,at_,w in((PA,aP,wP),(CO,aC,wC)):
        s=sizeM(lambda a,e:rowsI(z,a,e),KI,at_); s[0]+=at_['chi','v']*at_['L1']*at_['Lp']+at_['Bp']; s[1]+=12*at_['chi','v']*at_['L1']; s[4]+=12*at_['B']; fB+=[x/ww for x,ww in zip(s,w)]
    s=sizeM(rowsS,KS,aSS); s[5]+=Y*aSS['X']**2; fB+=[x/ww for x,ww in zip(s,wS)]; BB=max(fB,key=lambda x:float(x.mid()))
    bs=[rA*ck/(2**11*CS*hp),r0/(2**9*CS),c0/(2**10*CS),c0**2/(2**30*BB*CS**2)]; bst=bs[0].min(bs[1]).min(bs[2]).min(bs[3]); cond['D8']=[b0/bst]
    # ---- (D9)-(D11), C1, C12
    cond['D9']=[100*(sum((nu**n*nfl(s['X'],T5,t5)*bign for n,s in enumerate(S) if n),a_(0))+r0*y['X'])/X0]
    cc_=chc(nu)+(r0+c0/4)*hc; cond['C1']=[yn[CO]*cc_*8/(Lam*R0),rb/a_('0.0065'),5/ell]; ei=nu1**2; pB=(pt[PA]['B']+2*hP['B']*r0).max(pt[CO]['B']+2*hC['B']*r0); pth=pt[PA]['tau']+2*r0*y['d']; cond['C12']=[800*ei**3*pB,80*ei**2*pB,100*ei**3*pth]
    hB={**hC}; bl=sat(num(aI[BA],nu),hB,2*r0); QQ=max([v for k,v in bl.items()]+[nfl(s0X,a_(2),a_(2))*bign+0 for s0X in(S[0]['X'],)],key=lambda x:float(x.mid()))
    kp=rowsI(BA,bl,ee,True)[0]; kb=rowsI(BA,bl,arb_series([em2]),True)[0]; Kp=sum((kp[n]*e0**(n-2) for n in range(2,11)),a_(0))+(e0/em2)**9*kb[0]/em2**2
    Cf=3+sum((nu**n*bign*(2*sum(((2*m+1)*a_(4)**m*abs(c) for m,c in enumerate(s['H'])),a_(0))+2*sum(((1+2*abs(i))*a_(4)**abs(i)*abs(c) for i,c in st.Hstar(s['Bs']).items()),a_(0))) for n,s in enumerate(S)),a_(0))+4*r0*(6*y['G']+y['Hs'])
    cond['D10']=[400*e0*Kp]; cond['D11']=[e0*QQ**2*10**6,e0*Cf*1000]; cond['C13']=[a_(2*maxz[0])]
    rel=[sm_[0][i]/wP[i] for i in range(5)]
    out['K1share']=a_('3.06')*t5*K1p/e2; out['CMnoB']=max([1.0]+[float((hT[k]/hY[k]).mid()) for k in hT if k not in('B','J1')]); out['cmk']=max(((float((hT[k]/hY[k]).mid()),str(k)) for k in hT)); out.update(ep=ep,e2=e2,ec=ec,rL=rL,rS=rS,CM=CM,CS=CS,CL=CL,BB=BB,b0=b0,low=low,tail=tail,bst=bst,Kp=Kp,Q=QQ,Cf=Cf,yt=yt,g=(gP,gC,gS),small1=sm_[0][0],rel=rel,h0=h0,h1=h1,HT=HT,parts=(sm_[0],sm_[1],sm_[2]))
    dB=lambda yy,h:(r0+c0/4)*(l2*A*yy*h+3*Lam*R0*hp)
    out['C14']=[float((dB(yy,h)/(2*c0*hh['B'])).mid()) for yy,h,hh in((Y,hp,hP),(yn[CO],hc,hC))]; cond['C14']=[a_(x) for x in out['C14']]
    sh=smallM(lambda a,e:rowsI(PA,a,e),KI,pt[PA],hP,sc)[0]+hp*(2*lam*rL+rL*rL+2*cX*rL+rS*(2*cX*(lam+rL)+1)); cond['D13']=[a_('1.82')*CM*sh/hp]
    return cond,out,y
def nfl(l,x,t): return sum((abs(c)*(x**m+t**m if m else 1) for m,c in enumerate(l)),arb(0))
_sup={}; NS_=[400]
def supab(g,w):   # sup_[0,1] |sum c_i w(i) rho^i| by subdivision
    p=arb_poly([c*w(i) for i,c in enumerate(g)]); N=NS_[0]; key=(N,)+tuple(float(c.mid()) for c in p.coeffs()[:6])
    if key not in _sup: d=p.derivative(); _sup[key]=max(((abs(p((arb(i)+arb('0.5'))/N))+abs(d(arb((i+0.5)/N,0.5/N)))/(2*N)).upper() for i in range(N)),key=lambda x:float(x))
    return _sup[key]
_S={}
def load(q):
    if q in _S: return _S[q]
    raw=json.load(open(os.path.join(_h,'second_state9.json')))['state']; o=[]
    pa=lambda c:arb(c[0],c[1]) if isinstance(c,(tuple,list)) else arb(c)
    for s in raw[:q+1]:
        d={k:([[pa(c) for c in g] for g in w] if k in('chi','al','bs','k','v') else [arb(c) for c in w] if isinstance(w,list) else arb(w)) for k,w in s.items()}
        F=st.fields({k:([arb_poly(g) for g in w] if k in('chi','al','bs','k','v') else w) for k,w in d.items()}); d.update({k:[g.coeffs() for g in F[k]] for k in('b','kap','u')}); o.append(d)
    _S[q]=o; return o

def lg(x): x=x if isinstance(x,arb) else arb(x); return float((x.abs_upper().log()/arb(10).log()).mid()) if x.abs_upper()>0 else -999.
def allok(c): return all((x<1)==True for v in c.values() for x in v)
def proftest():   # TEST: grids, midpoints; not a proof
    from flint import acb; lam,A,t,Ms,rs=st.lam,st.A,st.th,st.Ms,st.rs; NS_[0]=20000; G=arb_poly(st.Gk[:70]); m=[0,0]+[g/Ms for g in st.Gk[:70]]; r={}
    r['F2'],r['F3']=[float(supab(m,lambda k,p=p:k**p)) for p in(2,3)]; r['sG']=float(supab(st.Gk[:70],lambda k:k)); NS_[0]=400; r['K4']=float(sum((abs(g)*(k+2)**4*arb('1.1')**(k+2) for k,g in enumerate(st.Gk[:70])),arb(0))/Ms)
    I=lambda f:acb.integral(lambda u,_:f(u),0,1).real; mm=lambda x:x*x*G(x)/Ms; J=[];II=[];D=[]
    for n in list(range(0,31))+[40,60,100,200,400]:
        ph=lambda x:sum((acb(c)*x**k for k,c in enumerate(phc)),acb(0)); phc=[]; u=arb(1)
        for k in range(45): phc.append(u); u=u*(-t)/(k+1)/(2*n+arb(5)/2+k)
        w=lambda u:2*u**4; ctx.prec=90
        j=I(lambda u:w(u)*mm(u*u)**n); i=I(lambda u:w(u)*G(u*u)*mm(u*u)**n); a1=I(lambda u:w(u)*G(u*u)*mm(u*u)**n*ph(u*u))/i; a2=I(lambda u:w(u)*mm(u*u)**n*ph(u*u))/j; ctx.prec=500
        J.append(float(j)*(n+1)**.5); II.append(float(i)*(n+1)**.5); D.append(float((n+2)*a1-(n+1)*a2))
    r['j0'],r['i0'],r['cD']=min(J),min(II),min(D)
    import math; R=float(rs); N=4000; Gf=[float(G(arb((i+.5)/N)).mid()) for i in range(N)]
    c=lambda n,g:math.sqrt(n+1)*n*sum(.5*math.log((i+.5)/N/R)**2*(1-2.9*((i+.5)/N-R)**2)**(n-1)*(Gf[i] if g else 1) for i in range(N))/N
    r['c3']=max(c(n,0) for n in list(range(1,40))+[60,100,200,400]); r['c3G']=max(c(n,1) for n in list(range(1,40))+[60,100,200,400]); xs=[arb(5+i)/1000 for i in range(0,996,5)]
    def V(n,src):   # x^{-2n}*source = src(x) polynomial ; V=x^{2n+1} g'
        g=[arb(0)]; cs=src.coeffs()
        for k in range(150): g.append(((cs[k] if k<len(cs) else 0)-4*t*g[k])/(4*(k+1)*(k+2*n+arb(5)/2)))
        ph=[arb(1)]
        for k in range(150): ph.append(ph[-1]*(-t)/(k+1)/(2*n+arb(5)/2+k))
        g=arb_poly(g); ph=arb_poly(ph); g=(g-ph*(g(arb(1))/ph(arb(1)))).derivative(); return max(abs(float((x**(2*n+1)*g(x)).mid())) for x in xs)
    pw=arb_poly([1]); sb=[];se=[]
    for n in range(13): sb.append(math.sqrt(n+1)*V(n,pw)); se.append(V(n,pw*G*((n+2)*lam*A))/math.sqrt(n+1)); pw=arb_poly((pw*G*(1/Ms)).coeffs()[:150])
    r['Sb'],r['SE']=max(sb),max(se); kv=[];ke=[]
    for i in range(6):
        b=2*i+arb(5)/2; F=lambda b,x:sum(hyc(b,t)[k]*x**k for k in range(60)); c1=arb_poly(hyc(b,t)); c2=arb_poly(hyc(2-b,t)); gr=xs[::4]
        f1=[c1(x) for x in gr]; d1=[c1.derivative()(x) for x in gr]; p2=lambda x:x**(1-b)*c2(x); q2=lambda x:(1-b)*x**(-b)*c2(x)+x**(1-b)*c2.derivative()(x)
        al,be=c1(arb(1)),c2(arb(1)); psi=[al*p2(x)-be*f for x,f in zip(gr,f1)]; dps=[al*q2(x)-be*d for x,d in zip(gr,d1)]; Wr=[f*dp-d*ps for f,d,ps,dp in zip(f1,d1,psi,dps)]; mv=0; me=0
        for a,x in enumerate(gr):
            tot=0
            for c_,s in enumerate(gr):
                u=x**(2*i+1)/(s**(2*i+1)*Wr[c_]); kk=float((u*(d1[a]*psi[c_] if x<s else dps[a]*f1[c_])).mid()); mv=max(mv,abs(kk)); tot+=abs(float((u*(d1[a]*dps[c_] if x<s else dps[a]*d1[c_])).mid()))*.02
            me=max(me,tot)
        kv.append(mv); ke.append(me)
    r['kV'],r['ke']=max(kv),max(ke); return r
def hyc(b,t):
    o=[arb(1)]
    for k in range(60): o.append(o[-1]*(-t)/(k+1)/(b+k))
    return o
def restest():   # control: a wrong coefficient of the start state must raise the residual
    S=[{k:([arb_poly(g) for g in w] if k in('chi','al','bs','k','v') else w) for k,w in s.items() if k not in('b','kap','u')} for s in load(9)[:3]]
    def big():
        r=st.evaluate(S,9); return max(c.n()+c.r for k,v in r.items() if k[:3]!='low' for c in v[1:3])
    a=big(); c=S[1]['chi'][0].coeffs(); d=c[3]*arb('1e-9'); c2=list(c); c2[3]+=d; c2[0]-=d; S[1]['chi']=[arb_poly(c2)]+S[1]['chi'][1:]; b=big(); S[1]['chi']=[arb_poly(c)]+S[1]['chi'][1:]; S[2]['H'][0]+=arb('1e-9'); return a,b,big()
if __name__=="__main__":
    fl=lambda x:float(x.abs_upper()); L=lambda x:'%.2f'%lg(x)
    print('TEST of the profile constants (grids):',{k:'%.7g'%v for k,v in proftest().items()}); print('used:',{k:P[k] for k in('j0','i0','cD','F2','F3','K4','sG','c3','c3G','kV','ke','Sb','SE')})
    s=load(9); j=json.load(open(os.path.join(_h,'start9.json'))); mxd=0; LL=fl(st.Lam)   # start9.json: E=sum E_k s^k, here powers of -s/Lambda
    for n in range(10):
        N=len(s[n]['X']); mxd=max([mxd,abs(fl(s[n]['tau'])/j['tau'][n]-1)]+[abs(fl(x)-y)/(1e-9+y) for x,y in zip(s[n]['X'],j['X'][n])]+[abs(sum(fl(c)*1.1**k for k,c in enumerate(g))-y)/(1e-9+y) for nm in('chi','al') for g,y in zip(s[n][nm],j[nm][0][n])]+[abs(fl(s[n]['E'][k])-j['E'][n][k]*LL**k)/(1e-9+j['E'][n][k]) for k in range(N)]+[abs(fl(s[n]['be'][k])-j['B'][n][k]*LL**k)/(1e-9+j['B'][n][k]) for k in range(N)])
    print('start state against the norm tables of start9.json (tau,X,chi,alpha,E,beta, orders 0..9): largest relative difference %.1e'%mxd)
    print('residual, orders 1,2: state %.0e; one coefficient of chi^(1) changed by 1e-9: %.0e; H^(2)_0 changed by 1e-9: %.0e'%restest())
    c,o,y=run(); print('nu=1e-8 R0=3e10, largest quotient left side / right side:'); [print('  (%s) %-7s %.3g'%(k,'ok' if all((x<1)==True for x in v) else 'FAILS',max(float(x.abs_upper()) for x in v))) for k,v in c.items()]; print('ALL CONDITIONS HOLD:',allok(c))
    import range_check as first; S1=json.load(open(os.path.join(_h,'start9.json'))); P1=dict(first.PAR); P1.update(R0='3e10',nu='1e-8',c0='2.5e-7'); ok1,r1=first.run(S1,first.facts(),P1,False); y1,t1=r1['y'],r1['yt']; ctx.prec=500; ctx.cap=81
    nm=dict(E='E',B='B',v='v',a='a',b='b',a1='aL',b1='bL',cchi='cx',cal='ca',Qa='Qa',XX='XX',cb='cb',Vb='Vbs',Hs='Hs',fk='fk',kc='ckk',dBp='dBp',dBc='dBc',fv='fv',cv='cvv',G='G',d='d',X='X',ya='ya',gS1='gX')
    print('log10 of the components of y, here / range_check.py:',' '.join('%s %s/%.2f'%(k,L(y[k]),lg(y1[v])) for k,v in nm.items())); print('largest difference of log10: %.3f'%max(abs(lg(y[k])-lg(y1[v])) for k,v in nm.items()))
    print('tube:',' '.join('%s %s/%.2f'%(k,L(o['yt'][k]),lg(t1[k])) for k in('v','a','b'))); ro=dict(CM='CM',CS='CS',BB='BB',b0='b0',bst='bs',Kp='Kp')
    print('log10, here / range_check.py:',' '.join('%s %s/%.2f'%(k,L(o[k]),lg(r1[v])) for k,v in ro.items()),'| Q %.3g C_f %.4g b0/b* %.3g | residual of the orders 1..9: 10^%s'%(fl(o['Q']),fl(o['Cf']),fl(o['b0']/o['bst']),L(o['low'])))
    print('tail/w, log10, path/core/S:',[[L(x) for x in t] for t in o['tail']])
    def ctl(nm,want,**k):
        try: c,o,_=run(**k); bad=[a for a,v in c.items() if not all((x<1)==True for x in v)]
        except AssertionError as ex: bad=['C13']
        print(('MARGIN ' if want else 'CONTROL'),nm,'holds' if not bad else 'fails: '+','.join(bad),'' if (not bad)==want else '  <-- UNEXPECTED')
    for nm,k in(('nu=1e-6',dict(nu='1e-6')),('nu=1e-7',dict(nu='1e-7')),('R0=1e9',dict(R0='1e9')),('c0=1e-5',dict(c0='1e-5')),('h_chi core 1e6',dict(hc='1e6')),('c_kappa=1e-5',dict(ck='1e-5')),('j0/50',dict(j0='0.00204')),('3000 F3',dict(F3='287880')),('residual 1e-15 mu^2 in row 1',dict(res='1e-15')),('h_B without the enlargement of Section 10',dict(hBsmall='1')),('all bounds x1.1, accepted parameters',dict(FI='1.1')),('start state coefficients x1e9',dict(big='1e9'))): ctl(nm,False,**k)
    for nm,k in(('nu=3.1623e-8',dict(nu='3.1623e-8')),('100 C_S',dict(CSf='100')),('all bounds x1.1 with h_chi=1e6, c0=1e-8',dict(FI='1.1',hp='1e6',c0='1e-8'))): ctl(nm,True,**k)
