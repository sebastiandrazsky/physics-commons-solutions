# COMPUTED (ball arithmetic). All conditions of sharper_range.md, Section 12, for a/M=1.
# usage: range_check.py start9.json [name=value ...]      accepted run: range_check.py start9.json R0=3e10 nu=1e-8 c0=2.5e-7
# Reads the start state (range_start.py) and the profile constants facts.json (range_prof.py). Names: E,B,v,a,aL,b,bL = E',beta' norms and the
# bounds v, a, a_1, b, b_1 of Lemma 7.2'; a letter p, c or s in front of an atom = path, core, surface S. The output lists every condition with both sides.
import sys,os,json
import range_prof as prof2
from range_prof import prof,arb,A,up,lam,t,rs,Ms,Gd,supabs,logd
from flint import arb_poly,ctx
from range_rows import *
from fractions import Fraction as Q
from flint import arb_series
QE=10; ctx.cap=QE+1
ctx.prec=260
class MS:            # majorants as power series in e with nonnegative coefficients, orders 0..QE; rules as in MajOps
    def __init__(s,v): s.v=v if isinstance(v,arb_series) else arb_series([v],ctx.cap)
    def _o(s,o): return o.v if isinstance(o,MS) else arb_series([abs(o)],ctx.cap)
    def __add__(s,o): return MS(s.v+s._o(o))
    __radd__=__add__; __sub__=__add__; __rsub__=__add__
    def __mul__(s,o): return MS(s.v*s._o(o))
    __rmul__=__mul__
    def __neg__(s): return s
    def __pow__(s,k):
        r=s
        for _ in range(k-1): r=r*s
        return r
class MSOps:
    def c(s,x): return MS(arb(abs(x.numerator))/x.denominator if isinstance(x,Q) else arb(abs(x)))
    def _z(s,x):
        c=x.v.coeffs(); assert c and (c[0]-1).contains(0) and up(c[0]-1)<A("1e-50"),c[:1]; return arb_series([arb(0)]+c[1:],ctx.cap)
    def exp(s,x): c=x.v.coeffs(); assert not c or c[0]==0; return MS(x.v.exp())
    def expm1(s,x): r=s.exp(x); return MS(r.v-1)
    def inv(s,x): return MS(1/(1-s._z(x)))
    def sqrt(s,x): return MS(2-(1-s._z(x)).sqrt())
    def ln(s,x): return MS(-((1-s._z(x)).log()))
def conv(a,f):       # the dictionary of atoms with every number M(v) replaced by f(v)
    return {k:(f(x.v) if isinstance(x,M) else (lambda x:lambda *z:f(x(*z).v))(x)) for k,x in a.items()}
def mx(*a):
    m=arb(0)
    for x in a:
        x=up(A(x))
        if not x<=m: m=x
    return m
def mn(*a):
    m=None
    for x in a:
        x=A(x).lower()
        if m is None or x<m: m=x
    return m
L10=lambda x:float((up(A(x)).log()/A(10).log()).mid()) if not A(x)==0 else -999.
PAR=dict(rb='0.005',R0='1e12',ck='1e-10',rA='1e-4',r0='1e-20',c0='1e-14',nu='1e-9',nu1='1e-5',it=60,hx='4e4',hc='1e8',wp3='3e4',wp4='1e12',wc1='1e2',wc3='1e6',wc4='1e12',ws4='1e12',w5='1e13',mCS='1',mST='1')
def facts():
    f=json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'facts.json'))); return {k:([A(y) for y in x] if isinstance(x,list) else A(x)) for k,x in f.items()}
def run(S,F,P_,show=True,want=False):
    ok=[]
    def chk(n,*prs): ok.append((n,all(bool(A(l)<A(r)) for l,r in prs),max([float((up(A(l))/A(r).lower()).upper()) if A(r)>0 else 1e99 for l,r in prs]),[(float(A(l)),float(A(r))) for l,r in prs]))
    J=A(1); a0=5*J/(2*lam); Lam=a0*Ms/4; R0,rb,ck,rA,r0,c0,nu,nu1=[A(P_[k]) for k in('R0','rb','ck','rA','r0','c0','nu','nu1')]
    e0,e1=nu*nu,nu1*nu1; r1=A("1.1"); Z=4*rb*rb*R0; l=-rb.log(); Grs=Gd(rs,0); g0=-rs*rs*prof.M2(rs)/Ms; Gst=a0*Grs
    p2=A(2).sqrt(); T5=4*p2*R0*A("1.001"); T3=2*p2*R0*A("1.001"); t5=64*p2/R0*A("1.001"); Y=(A("1.01")*T5+r1)/2; Yc=(Z+r1)/2; Z1=A("1.02")*T5
    ew=A("1.02")*t5/rb; eD=A("6.1")*ew/rb; eB=A("6.3")*t5/rb.sqrt(); Pp,Pc=A("2.03")/rb,2*Z
    chk('(D1) start file covers the ring',(Z1,A(S['ZW'])),(nu,nu1))
    q=S['q']; w=lambda m,z:1 if m==0 else 2*z**m
    def N(k,p,n_,z,n0=0,m0=0): return up(sum((A(x)*w(m,z)*n_**n for n,r in enumerate(S[k][p]) if n>=n0 for m,x in enumerate(r) if m>=m0 and x!=0),arb(0)))
    def NS(k,n_,z,n0=0): # values on S, symmetric
        return up(sum((A(x)*w(m,z)*n_**n for n,r in enumerate(S[k]) if n>=n0 for m,x in enumerate(r) if x!=0),arb(0)))
    # ---- start state: D = chi - A G = D_0(rho) + D_T
    CO=[[A(y) for y in r] for r in S['chi0']]; KN=lambda f:up(sum((up(f(r))*nu**(n+1) for n,r in enumerate(CO)),arb(0)))     # norm of K: sum over the orders of absolute values
    aD=lambda p,sh=0:KN(lambda c:sum((abs(x)*(A(k+sh)**p if p else 1)*r1**(k+sh) for k,x in enumerate(c)),arb(0)))
    dT=sum((N('chi',p,nu,Z1,1,1) for p in range(3)),arb(0)); 
    h0,h1=up(KN(lambda c:arb_poly(c)(rs))/Gst),up(KN(lambda c:arb_poly(c).derivative()(rs)*rs+2*arb_poly(c)(rs))/Gst); H0=A("1.67")*aD(0)/Gst; HT=A("1.67")*dT/Gst
    # ---- Section 5: adapted path of the start state
    x=mx(h0,h1/g0)*A("1.02")+400/R0
    for _ in range(6):
        xl=(45*x*x+2*A("1.02")**2*t5/rs+A("1.01")*(h1+55*H0*x+6*HT))/g0; xg=4*x*x+2*A("1.02")**2*t5/rs+A("1.01")*(h0+A("1.1")*h1*x+55*H0*x*x+A("1.1")*HT); x=mx(xl,xg)*(1+A("1e-6"))
    ep=up(x+ck); xl=(45*x*x+2*A("1.02")**2*t5/rs+A("1.01")*(h1+55*H0*x+6*HT))/g0; xg=4*x*x+2*A("1.02")**2*t5/rs+A("1.01")*(h0+A("1.1")*h1*x+55*H0*x*x+A("1.1")*HT)
    chk('(D2) base path',(xl,x),(xg,x),(x,A("0.001")),(H0+HT,A("0.001")))
    cA=A("1.02")/Gst; chk('(D3) contraction',(100*ep+2000/R0+60*cA*rA+70*(H0+HT)+2*h1,A("0.25")),(3,g0),(cA*rA,A("0.01")))
    chk('(C2) path',(ep,A("1e-6")),(5*ep/rb,A("1e-3")),(eD*l,A("0.005")),(5,l),(rb,A("0.0065")),(A("1e6"),Z),(100/(R0*Z),ep))
    cN=A("1.13")*l+A("1.1"); cV=A("2.32")*l+A("3.5")
    FD=KN(lambda c:supabs(logd([arb(0),arb(0)]+c,2),1000)); FD0=KN(lambda c:supabs(c,1000))
    e2=A("1.01")*(F['F3']*ep+F['K4']*ep*ep/2)+A("3.5")*ep*(F['F2']+F['F3']*ep+F['K4']*ep*ep)+A("3.06")*t5*F['K1T']+A("1.05")*(FD+aD(3,2)*(ep+3*t5)+8*r1*r1*dT)/(a0*Ms)
    def rest(hx): return 10*r0*hx/(a0*Ms)
    cln=mx(1/rs**2,((rs/rb).log()/(rs-rb))**2); CNt=A("4.8")*(prof2.SG(0,2)+prof2.SG(1,2))/Ms+A("4.8")*(aD(1,2)+aD(0,2)+3*r1*r1*dT)/(a0*Ms)
    ce=F['c3']; i0,j0,cD=F['i0'],F['j0'],F['cD']; CG=F['CG']
    # ---- laws of the state
    def laws(n_): # r_L, r_s, sum for B(s)
        rL=rS=rb_=arb(0)
        for n in range(1,q+1):
            for k in range(S['I']+1):
                E,B=A(S['E'][n][k])*Lam**k,A(S['B'][n][k])*Lam**k
                rL=rL+n_**n*((k+1)*E+B)*R0**k*A(1+k)**A("1.5")
                if k: rS=rS+n_**n*Y/Lam*k*(k+1)*(E+B)*R0**(k-1)*A(1+k)**A("1.5")
                rb_=rb_+n_**n*B*Lam/(k+1)*(A("1.1")*T5)**(k+1)
        return up(rL),up(rS),up(rb_)
    rL,rS,_=laws(nu); rL1,rS1,rB1=laws(nu1)
    X0=(a0**2*(144*lam**2/175-16)).sqrt(); XT=T5
    dXs=sum((A(x)*w(m,XT)*nu**n for n,r in enumerate(S['X']) if n for m,x in enumerate(r)),arb(0))
    # core chi (Lemma 7.1 of explicit.md)
    def Sr(b,c,x,p=0):
        s=arb(0);u=arb(1)
        for k in range(120): s+=u*(A(k)**p if p else 1); u=u*x/((b+k)*(c+k))
        return up(s+2*u*A(121)**p)
    Cc0=r1*(Sr(A(2),A("3.5"),t*r1)/8+Sr(A(1),A("3.5"),t*r1)/10)+Sr(A(2),A("3.5"),t)/8*(Sr(A(1),A("2.5"),t*r1)+Sr(A(1),A("2.5"),t*r1,1))/A("0.0861"); Cc=Cc0/(1-12*Cc0/(Z-r1)); chk('(C8) core chi',(12*Cc0,Z/2))
    kV=mx(*F['kVi'],F['kVt'])*A("1.01"); ke=mx(*F['kei'],F['ket'])*A("1.01"); Cm=Sr(A(2),A("2.5"),t); Sb,Se=mx(*F['SBi'],F['SBt']),mx(*F['SEi'],F['SEt']); zc=12/(Z-r1)
    # ---- majorants
    O=MajOps(arb)
    BI=[None]
    def atoms(n_,inc=None,s=None,zr=None):   # bounds p at the start state (norms with nu=n_), plus s times the increments inc
        g=lambda k:(s*inc[k] if inc else arb(0))+(r0*BI[0][k] if BI[0] else 0); rl,_,rB=(rL1,rS1,rB1)
        out={}
        for kind,z,pp,yy in(('p',Z1,Pp,Y),('c',zr or Z,4*zr if zr else Pc,(zr+r1)/2 if zr else Yc)):
            i=lambda k:g(kind+k); Bs=(lam**2*a0*A("1.1")*Lam*T5+rB1) if not(zr and kind=='c') else (lam**2*a0+rL1)*yy*(a0*CG+1)
            a={'e':M(n_**2),'rho':M(r1),'y':M(yy),'tau':M(sum((A(x)*n_**n for n,x in enumerate(S['tau'])),arb(0))+i('tau')),'kap':M(N('kap',0,n_,z)+i('kap')),
               'L1':M(lam+rl+i('law')),'Lp':M(lam+rl+i('law')),'I2':M(lam+rl+i('law')),'Bp':M(lam**2*a0+rl+i('law')),'B':M(Bs+i('B')),'J1':M(A("1.2")*Bs+i('B'))}
            v0={f:N(f,0,n_,z) for f in('chi','al','b','u')}; v1={f:N(f,1,n_,z) for f in v0}
            if kind=='p':      # on paths: sup over real x plus the change of rho (Section 5'), order 0; norms for the orders >=1
                n0,n1=[{f:N(f,p,n_,z,1) for f in('chi','al')} for p in(0,1)]; dG,dG1=F['G1']*A("1.001")*ep+F['KG2']*ep*ep/2,F['KG2']*A("1.01")*ep; GG,GV=Gd(A(0),0)+dG,F['G1']+dG1; k12=12*lam*a0
                v0['chi'],v1['chi'],v0['al'],v1['al']=a0*GG+n0['chi'],a0*GV+n1['chi'],k12*(A("0.101")+GG/lam**2)+2+n0['al'],k12*(A("0.101")+GV/lam**2)+n1['al']
            for f in v0: a[f]=M(up(v0[f])+i(f))
            dv={f:up(v1[f])+i('V'+f) for f in v0}
            a['gr']=(lambda dv,pp:lambda f,h:M(2*pp*dv[f]*dv[h]))(dv,pp); a['fl']=(lambda dv,pp:lambda f:M(2*pp*dv[f]))(dv,pp); a['rd']=(lambda dv:lambda f:M(2*dv[f]))(dv); out[kind]=a
        i=lambda k:g('p'+k); H=sum((A(x)*(2*m+1)*Z1**m*n_**n for n,r in enumerate(S['H']) for m,x in enumerate(r)),arb(0))+i('H')
        hs=sum((A(x)*Z1**abs(m-S['I'])*n_**n for n,r in enumerate(S['Hs']) for m,x in enumerate(r)),arb(0))+i('Hs')
        s_={'e':M(n_**2),'T':M(T5),'Ti':M(t5),'iw':M(A("1.01")*t5),'y':M(Y),'u':out['p']['u'],'al':out['p']['al'],'kap':out['p']['kap'],'X':M(NS('X',n_,Z1)+i('X')),'tau':out['p']['tau'],'Bs':M(NS('Bs',n_,Z1)+i('Bs'))}
        for k in('H1','H2','dh','dhb'): s_[k]=M(H)
        for k in('Hs','Hs2'): s_[k]=M(hs)
        out['s']=s_; return out
    QM=80                       # Section 4.3: rows at the start state as majorant power series in mu; the coefficient of mu^n in an atom is the norm of that order
    def musers():
        old=ctx.cap; ctx.cap=QM+5; CAP=ctx.cap; e_=arb_series([0,0,1],CAP)
        def sr(f): return MS(arb_series([up(A(f(n))) for n in range(q+1)],CAP))
        out=[]; I_=S['I']; tb=sr(lambda n:S['tau'][n]).v
        for kind,z,pp,yy in(('p',Z1,Pp,Y),('c',Z,Pc,Yc)):
            nn=lambda k,p:(lambda n:sum((A(x)*w(m,z) for m,x in enumerate(S[k][p][n]) if x!=0),arb(0)))
            sb=arb_series([A("1.1")*Lam*T5 if n==0 and kind=='p' else up(yy*nn('chi',0)(n)) for n in range(q+1)],CAP); pw=[arb_series([1],CAP)]     # s=y chi, all orders
            for k in range(I_+1): pw.append(pw[-1]*sb)
            law=lambda c0,key,f,d=0:arb_series([c0],CAP)*pw[d]+sum((arb_series([A(S[key][n][k])*f(k) for n in range(q+1)],CAP)*pw[k+d] for k in range(I_+1)),arb_series([0],CAP))
            BB_=law(lam**2*a0,'B',lambda k:A(1)/(k+1),1); z_=2*e_*e_*BB_*(2*e_).exp()/(1-e_**3*tb); J_=(e_.exp()*(2-(1-e_**3*tb).sqrt())*(1-(1-z_).sqrt())).coeffs()     # J_1=e^-2 int[(that+2e^2 B(ts))^(1/2)-that^(1/2)]dt
            assert all(c.contains(0) and up(c)<A("1e-40") for c in J_[:4]); J_=arb_series(J_[4:],CAP)
            x={'e':MS(e_),'rho':MS(r1),'y':MS(yy),'tau':MS(tb),'kap':sr(nn('kap',0)),'B':MS(BB_),'J1':MS(J_),'L1':MS(law(lam,'E',lambda k:1)),'Lp':MS(law(lam,'E',lambda k:k+1)),'I2':MS(law(lam/2,'E',lambda k:A(1)/(k+2))),'Bp':MS(law(lam**2*a0,'B',lambda k:1))}
            for f in('chi','al','b','u'): x[f]=sr(nn(f,0))
            dv={f:sr(nn(f,1)) for f in('chi','al','b','u')}
            if kind=='p':
                for f,g in(('chi',x),('al',x),('chi',dv),('al',dv)):       # order 0: the bounds on paths
                    c=g[f].v.coeffs(); c[0]=up(base['p'][f].v if g is x else base['p']['rd'](f).v/2); g[f]=MS(arb_series(c,CAP))
            x['gr']=lambda f,h:MS(2*pp*dv[f].v*dv[h].v); x['fl']=lambda f:MS(2*pp*dv[f].v); x['rd']=lambda f:MS(2*dv[f].v)
            out.append([G.v.coeffs()[:QM+1] for G in interior(O2,x)])
            if kind=='p': xp=x
        sy=lambda k:(lambda n:sum((A(x)*w(m,Z1) for m,x in enumerate(S[k][n])),arb(0)))
        s_={'e':xp['e'],'T':MS(T5),'Ti':MS(t5),'iw':MS(A("1.01")*t5),'y':MS(Y),'u':xp['u'],'al':xp['al'],'kap':xp['kap'],'tau':xp['tau'],'X':sr(sy('X')),'Bs':sr(sy('Bs'))}
        for k in('H1','H2','dh','dhb'): s_[k]=sr(lambda n:sum((A(x)*(2*m+1)*Z1**m for m,x in enumerate(S['H'][n])),arb(0)))
        for k in('Hs','Hs2'): s_[k]=sr(lambda n:sum((A(x)*Z1**abs(m-I_) for m,x in enumerate(S['Hs'][n])),arb(0)))
        out.append([G.v.coeffs()[:QM+1] for G in surface(O2,s_,Q(1))]); ctx.cap=old; return out
    O2=MSOps(); e2_=lambda e:mn(e*A("1e4"),A("1e-9"))
    def maj(a,e,first):   # for each row: sum over n>=k+first of e^(n-k) c_n, c_n = majorant of the coefficient of e^n; the orders n<k vanish identically (Lemma 2.1)
        E2=e2_(e); out=[]; r=(e/E2)
        for kind,f,ks in(('p',interior,KI),('c',interior,KI),('s',lambda O,x:surface(O,x,Q(1)),KS)):
            x=dict(a[kind]); y=conv({k:v for k,v in x.items() if k!='e'},MS); y['e']=MS(arb_series([0,1],QE+1)); z=dict(x); z['e']=M(E2)
            ser=f(O2,y); num=f(O,z); o=[]
            for G,H,k in zip(ser,num,ks):
                c=G.v.coeffs(); c=c+[arb(0)]*(QE+1-len(c)); o.append((sum((c[n]*e**(n-k) for n in range(k+first,QE+1)),arb(0)),r**(QE+1-k)*H.v/E2**k))
            out.append(o)
        return out
    dif=lambda U,V:[[up((u[0]-v[0])/st[0])+up((u[1]-v[1])/st[0]) for u,v in zip(x,y)] for x,y in zip(U,V)]
    tot=lambda U:[[up(u[0]+u[1]) for u in x] for x in U]
    def pres(x):     # majorant of the part of order >=2 in e of `pressure`, divided by e^2 (the orders 0 and 1 vanish)
        y=conv({k:v for k,v in x.items() if k!='e'},MS); y['e']=MS(arb_series([0,1],QE+1)); E2=e2_(e0); z=dict(x); z['e']=M(E2)
        c=pressure(O2,y).v.coeffs(); c=c+[arb(0)]*(QE+1-len(c)); return up(sum((c[n]*e0**(n-2) for n in range(2,QE+1)),arb(0))+(e0/E2)**(QE-1)*pressure(O,z).v/E2**2)
    W5=R0; WI=[1,1,A(P_['wp3']),A(P_['wp4']),A(P_['w5'])]; WC=[A(P_['wc1']),A(P_['wc1']),A(P_['wc3']),A(P_['wc4']),A(P_['w5'])]; WS=[1,1,W5,W5,A(P_['ws4']),W5]   # weights of the rows: path, core, S
    base=atoms(nu1); m0_=[maj(base,e0,1)]
    full1=[[H.v/e1**k for H,k in zip(f(O,dict(base[kd],e=M(e1))),ks)] for kd,f,ks in(('p',interior,KI),('c',interior,KI),('s',lambda O,x:surface(O,x,Q(1)),KS))]     # majorants at nu_1, for the orders n>80
    def incs(y): # increments of the atoms from the bounds y
        H6=6*y['G']; lp,lc=2*(y['E']+y['B'])+4*rS*y['a'],2*(y['E']+y['B'])+4*rS*y['cx']
        Bp=A("1.1")*(y['dBp']+rL*y['ya'])+A("0.01")*y['d']; Bc=A("1.1")*(y['dBc']+rL*Yc*y['cx'])+A("0.01")*y['d']
        return dict(pchi=y['aL'],pVchi=mx(y['v'],y['bL']),pal=y['al'],pVal=y['al'],pb=H6+y['bst'],pVb=H6+y['bst'],pkap=H6+y['kk']+y['fk'],pu=H6+y['vv'],pVu=H6+y['vv'],ptau=y['d'],plaw=lp,pB=Bp,pH=H6,pHs=y['Hs'],pBs=y['Vbs'],pX=y['X'],
            cchi=y['cx'],cVchi=y['cx'],cal=y['ca'],cVal=y['ca'],cb=H6+y['cb'],cVb=H6+y['cb'],ckap=H6+y['ckk'],cu=H6+y['cvv'],cVu=H6+y['cvv'],ctau=y['d'],claw=lc,cB=Bc)
    st=[None]
    def step(y,data=1,tube=None):   # all inequalities of Sections 6-8 (tube: the values of the first pass are known)
        y=dict(y); K=tube or y; n={}
        s=st[0]; inc=incs(y); mp,mc,ms=dif(maj(atoms(nu1,inc,s),e0,1),m0_[0])
        sC=a0*CG+N('chi',0,nu,Z,1)+r0*hc; lE=A("3.6") if not tube else A(2); lB=A("1.8") if not tube else A(1)
        E,B,a,cx=K['E'],K['B'],y['aL'],K['cx']
        g1=data+mp[0]+(2*lam*rL+rL*rL)*a+lE*cX*rL*E+(2*cX*(lam+1)+1)*rS*a; g2=data+mp[1]+12*rL*a+12*cX*rS*a; g3=data*WI[2]+mp[2]; g4=data*WI[3]+mp[3]; g5=data*WI[4]+mp[4]+12*rL*y['ya']
        h1_=data*WC[0]+mc[0]+(2*lam*rL+rL*rL)*cx+2*sC*rL*E+(2*sC*(lam+1)+1)*rS*cx; h2_=data*WC[1]+mc[1]+12*rL*cx+12*sC*rS*cx; h3_=data*WC[2]+mc[2]; h4_=data*WC[3]+mc[3]; h5_=data*WC[4]+mc[4]+12*rL*Yc*cx
        if tube: h1_,h2_,h3_,h4_,h5_=[K['h%d'%i] for i in range(1,6)]
        n.update(g1=g1,h1=h1_,h2=h2_,h3=h3_,h4=h4_,h5=h5_)
        gS1=data+nu*K['X']/2; gS=[data*WS[i]+ms[i] for i in range(6)]
        if tube: gS1,gS=K['gX'],[K['gS%d'%i] for i in range(6)]
        n['gX']=gS1; n.update({'gS%d'%i:x for i,x in enumerate(gS)})
        p1=lB*B+lE*lam*cX*E+g1; pc=B+2*lam*sC*E+h1_; n['p1']=p1; n['pc']=pc; n['cx']=Cc*K['pc'] if tube else Cc*y['pc']
        err=2*lam*E*(A("1.8")*eX+(a0*F['c3G']+ce*eX)*e2)+ce*e2*B
        pm=err+g1 if not tube else p1
        ee0=5*ep*(lam**2*a+y['p1'])+A("1.01")*eD*(y['v']+y['bL']); ee1=ep*(A("2.7")*y['v']+5*y['b']); n['e1']=ee1
        n['v']=A("1.01")*((Sb*B+Se*E if not tube else 0)+kV*(((err+g1 if not tube else y['p1'])+ee0)/4+A("1.02")*rb/10*(K['pc']+B+2*lam*cX*E+zc*cx)+2*ep*cx)+ke*ee1)+A("1.01")*Cm*(2*ep*cx*(1+t)+(pm+ee0)/4+t/5*ee1)
        n['aL']=2*ep*cx+A("1.01")*(y['v']+y['e1']); n['bL']=(1+5*ep)*(2*y['aL']+(1+2*ep)*y['v']); n['a']=2*ep*cx+A("1.01")*l*y['v']+l*y['e1']; n['b']=(1+5*ep)*(2*y['a']+(1+2*ep)*y['v'])
        n['SL']=12*lam*a+6*lE*cX*E+g2; n['SP']=12*lam*cx+12*sC*E+h2_; n['ca']=A("1.1")*(gS[0]+K['SP'])
        qb=lambda S_,c:rb/4*(S_+zc*c)+3*ep*c
        n['Qa']=gS[0]+y['SL']+qb(K['SP'],K['ca']); n['al']=cV*y['Qa']
        if not tube:
            x2=g1+5*ep*(lam**2*a+y['p1'])+eB*(y['v']+y['bL'])+err+A("0.4")*rb**A("2.5")*(y['pc']+B+2*lam*cX*E+zc*cx)
            xa=g2+5*ep*y['SL']+eB*(A("1.1")+cV)*y['Qa']+12*(A("1.8")*eX+(a0*F['c3G']+ce*eX)*e2)*E+A("0.4")*rb**A("2.5")*(h2_+12*(sC+cX)*E+zc*y['ca'])
            XX=t/2*(4*gS1+4*y['e1']+x2+8*rb**A("1.5")*ep*cx)+lam/12*(4*gS[1]+xa+4*rb**A("1.5")*ep*y['ca']); n['XX']=XX
            n['E']=y['XX']/(lam*a0*i0*cD); n['B']=(1+1/cD)*y['XX']/j0
        else: n['E'],n['B'],n['XX']=E,B,K['XX']
        n['cb']=A("1.1")*h3_; Qb=g3+qb(h3_,K['cb']); n['Vbs']=A("1.1")*Qb if not tube else K['Vbs']; n['bst']=cV*Qb; Vb=K['Vbs']
        n['Hs']=A("2.05")*(1+T3)*Vb; n['fk']=(1+T3)*Vb+gS[4]; n['ckk']=A("1.1")*(K['fk']+h4_); n['kk']=cN*(K['fk']+g4+qb(h4_,K['ckk']))
        n['ya']=T3/4*A("1.01")*((y['v']+y['e1'])/3+2*ep*cx); n['dBp']=(A("3.6") if not tube else 1)*Lam*R0*B+lam**2*a0*y['ya']; n['dBc']=Lam*R0*B/8+lam**2*a0*Yc*cx
        n['fv']=A("0.51")*K['Hs']+gS[2]; Svp=6*y['kk']+12*y['dBp']+A("1.1")*Qb+y['bst']+g5; Svc=6*K['ckk']+12*K['dBc']+2*K['cb']+h5_
        n['cvv']=A("1.1")*(K['fv']+Svc); Qv=K['fv']+Svp+qb(Svc,K['cvv']); n['vv']=cV*Qv; n['Vv']=A("1.1")*Qv if not tube else K['Vv']
        n['G']=A(4)/3*(A("0.5")*(1+T3)*Vb+A("0.76")*K['Hs']+K['Vv']+gS[3]) if not tube else K['G']; n['d']=A("1.01")*K['G']+2*K['fv']+2*gS[5]
        n['X']=(A("4.05")/R0+2*t5*ep)*A("1.03")/X0*(2*K['d']+gS[5]); return n if P_['mST']=='1' else {k:x*A(P_['mST']) for k,x in n.items()}   # mST, mCS: safety factors, only for the margin test
    keys='E B v a b aL bL e1 p1 pc cx SL SP ca Qa al XX cb Vbs bst Hs fk ckk kk dBp dBc fv cvv vv Vv G d X ya g1 gX h1 h2 h3 h4 h5 gS0 gS1 gS2 gS3 gS4 gS5'.split()
    hx,hc=A(P_['hx']),A(P_['hc']); e2=e2+rest(hx); e3=cln/2*e2; chk('(C6) eps_3',(e3,A("0.1"))); chk('(C7) level on the tube',(ck*(CNt+1+3*rA/(a0*Ms)),A("0.0625")))
    eX=a0*(F['G1']*A("1.001")*ep+F['KG2']*ep*ep/2)+FD0+aD(1)*A("1.01")*ep+dT+r0*hx; cX=a0*Gd(A(0),0)+eX; rL=rL+r0*hx*10; rS=rS+r0*hx*10*Y/(Lam*R0/2)
    st[0]=A(P_.get('s','1e-35'))
    def fix(tube=None,start=None):
        y=start or {k:arb(0) for k in keys}
        for it in range(int(P_['it'])*8):
            n={k:x*A("1.00001") for k,x in step(y,1,tube).items()}; g=max(float((n[k]/y[k]).upper()) if not y[k]==0 else 9. for k in keys if not n[k]==0); 
            y={k:(up(n[k])).mid() for k in n}
            if max(L10(x) for x in y.values())>40: return None
            if g<1+1e-7 and it>10: break
        else: return None
        y={k:x.mid() for k,x in y.items()}
        for _ in range(3):
            n=step(y,1,tube); 
            if all(bool(n[k]<y[k]) or (tube and n[k]<=y[k]*A("1.0001") and k in('E','B','XX')) or n[k]==0 for k in n): return y
            y={k:(mx(y[k],n[k])*A("1.001")).mid() for k in n}
        return None
    try: y=fix()
    except AssertionError as ex: y=None; ok.append(('(C13) majorants finite '+str(ex)[:60],False,9))
    if y is None: ok.append(('(D4) linear inequality has a solution',False,9)); return ok,None
    quo=lambda n,y:float(max((n[k]/y[k] for k in n if not n[k]==0),key=lambda x:float(x)).upper()); known=('E','B','XX')
    ok.append(('(D4) linear inequality has a solution',True,0,[(quo(step(y),y),1)]))
    yt=fix(tube=y); 
    if yt is None: ok.append(('(D5) the same on the tube',False,9)); return ok,dict(y=y)
    ok.append(('(D5) the same on the tube',True,0,[(quo({k:v for k,v in step(yt,1,y).items() if k not in known},yt),1)]))
    # ---- Section 10
    CM=mx(1,*[yt[k]/y[k] for k in('v','a','b','aL','bL','ya','al','bst','kk','vv','dBp') if not y[k]==0]); CL=lam**2*yt['a']+yt['p1']
    hchi=mx(y['a'],y['b'],y['v']); chk('(D6) h_chi',(hchi,hx),(y['cx'],hc),(20*(y['E']+y['B']),hx)); inc=incs(y)
    for k,yy,h in(('p',Y,hx),('c',Yc,hc)): inc[k+'chi'],inc[k+'Vchi'],inc[k+'law']=[mx(inc[k+z],h) for z in('chi','Vchi','law')]; inc[k+'B']=mx(inc[k+'B'],A("1.2")*(lam**2*a0*yy*h+3*Lam*R0*hx)+inc[k+'tau'])
    for yy,h,k in((Y,hx,'p'),(Yc,hc,'c')): chk('(C14) weight of B and J_1, '+dict(p='path',c='core')[k],((r0+c0/4)*(A("1.1")*(lam**2*a0*yy*h+3*Lam*R0*hx)+A("0.01")*y['d']),2*c0*inc[k+'B']))
    supB=A("1.1")*(Lam*R0*y['B']+(lam**2*a0+rL)*Y*yt['a'])+A("0.01")*y['d']; CM=mx(CM,supB/inc['pB'],(2*(y['E']+y['B'])+4*rS*yt['a'])/hx); CS=204*(8*CM+CL/(10*hx)+1)*A(P_['mCS'])     # B(s), J_1 in the sup norm on the tube
    s1=dif(maj(atoms(nu1,inc,st[0]),e0,1),m0_[0])[0][0]+((2*lam+rL)*rL+2*cX*rL+(2*cX*(lam+1)+1)*rS)*hx; chk('(D13) small terms of row (1) in the sup norm',(A("1.82")*CM*s1,hx))
    ok.append(('(D14) classes of the atoms',classes(),0))
    top=atoms(nu1,inc,2*c0); real=atoms(nu,inc,2*r0,A(2))['c']; mt=tot(maj(top,e0,0)); mt1=tot(maj(top,e0,1)); nl=lambda a,b,ks:[a[i] if i in ks else b[i] for i in range(len(a))]     # leading parts of (3),(4),(S2)-(S4) are affine (Lemma 2.1): only orders >=1 in e count
    mt=[nl(mt[0],mt1[0],(0,1,4)),nl(mt[1],mt1[1],(0,1,4)),nl(mt[2],mt1[2],(5,))]; BB=mx(*[u/w for u,w in zip(mt[0],WI)],*[u/w for u,w in zip(mt[1],WC)],*[u/w for u,w in zip(mt[2],WS)],1)
    BI[0]={k:2*v for k,v in inc.items()}; m0_[0]=maj(atoms(nu1),e0,1); n=step(y); nt=step(yt,1,y); BI[0]=None      # the same inequalities at every state within r_0 of the start state
    ok.append(('(D12) inequalities (D4),(D5) for all states of the iteration',all(bool(n[k]<y[k]) or n[k]==0 for k in n) and all(bool(nt[k]<yt[k]) or nt[k]==0 or (k in('E','B','XX') and bool(nt[k]<=yt[k]*A("1.0001"))) for k in nt),0,[(quo(n,y),1),(quo({k:v for k,v in nt.items() if k not in known},yt),1)]))
    chk('(D7) c_0',(5*c0*hx,Lam),(r0,c0/8)); tr=(nu/nu1)**(QM+1-2*max(KI+KS)); mu_=musers(); ser=lambda c,k:up(sum((x*nu**(n-2*k) for n,x in enumerate(c) if n>=2*k+q+1),arb(0))); TL=[mx(ser(u,k)/a,ser(v,k)/b)*a for u,v,k,a,b in zip(mu_[0],mu_[1],KI,WI,WC)]+[nu**(q+1)*sum((A(x)*w(m,Z1) for m,x in enumerate(S['X'][q])),arb(0))/2]+[ser(u,k) for u,k in zip(mu_[2],KS)]
    res=S['res']; wt=WI+[1]+WS; mj=[mx(u/a,v/b)*a for u,v,a,b in zip(full1[0],full1[1],WI,WC)]+[arb(0)]+full1[2]
    b0=mx(*[(sum((A(x)*nu**n for n,x in enumerate(r) if n),arb(0))+v+tr*m)/w for r,m,v,w in zip(res,mj,TL,wt)])
    bs=mn(rA*ck/(2**11*CS*hx),r0/(2**9*CS),c0/(2**10*CS),c0**2/(A(2)**30*BB*CS**2)); chk('(D8) residual of the start',(b0,bs))
    Bl=top['p']['B'].v; ta=top['p']['tau'].v; chk('(C12) J_1',(e1**3*8*Bl,A("0.01")),(e1**2*4*Bl,A("0.05")),(e1**3*ta,A("0.01"))); chk('(C1) core',(4*Yc*(a0*CG+N('chi',0,nu,Z,1)+(r0+c0)*hc)/(a0*Ms),R0/8))
    chk('(D9) X',(up(dXs)+r0*y['X'],X0/100)); Kp=pres(real);  chk('(D10) pressure',(4*e0*Kp,A("0.01")))
    Cf=3+sum((nu**n*2*sum((A(x)*(2*m+1)*A(4)**m for m,x in enumerate(r)),arb(0)) for n,r in enumerate(S['H'])),arb(0))+sum((nu**n*2*sum((A(x)*(1+2*abs(m-S['I']))*A(4)**abs(m-S['I']) for m,x in enumerate(r)),arb(0)) for n,r in enumerate(S['Hs'])),arb(0))+4*r0*(inc['pH']+inc['pHs'])
    QQ=mx(*[real[k].v for k in('chi','al','b','kap','u','tau','L1','I2','B','J1')],*[real['rd'](f).v for f in('chi','al','b','u')],up(X0+dXs)+r0*y['X']); chk('(D11) chart',(e0*QQ*QQ,A("1e-6")),(e0*Cf,A("1e-3")))
    if show:
        nm='(1) (2) (3) (4) (5) (S1) (S2) (S2V) (S3) (S3V) (S4) (S5)'.split(); print('residual of the start state divided by the row weight, log10, orders 1..9 / orders 10..80 / orders >80:',' '.join('%s %.0f/%.1f/%.0f'%(k,L10(sum((A(x)*nu**n for n,x in enumerate(r) if n),arb(0))/v),L10(t/v),L10(tr*m/v)) for k,r,t,m,v in zip(nm,res,TL,mj,wt)))
        print('closed ball: Q %.3g C_f %.4g atoms'%(float(QQ),float(up(Cf))),{k:'%.2g'%float(real[k].v) for k in('chi','al','b','kap','u','tau','L1','B','J1')})
        print("nu 1e%.2f  e_* 1e%.2f"%(L10(nu),L10(e0)),"R0 1e%.1f"%L10(R0),"| eps_p %.2e eps_2 %.2e eps_chi %.2e r_L %.2e r_s %.1e"%tuple(float(up(x)) for x in(ep,e2,eX,rL,rS)))
        print("bounds per unit data (log10):",' '.join('%s %.1f'%(k,L10(y[k])) for k in y)); print("tube:",' '.join('%s %.1f'%(k,L10(yt[k])) for k in('v','a','b','al','vv')),"| C_M %.1f C_S %.1f frakB %.1f b_0 %.1f b_* %.1f K_p %.1f"%tuple(L10(x) for x in(CM,CS,BB,b0,bs,Kp)))
    return ok,dict(y=y,yt=yt,ep=ep,CM=CM,CS=CS,BB=BB,b0=b0,bs=bs,Kp=Kp)
if __name__=="__main__":
    S=json.load(open(sys.argv[1])); P_=dict(PAR); P_.update(x.split('=') for x in sys.argv[2:] if '=' in x); F=facts(); ok,r=run(S,F,P_)
    print("conditions (left side < right side):")
    for n,c,q,*prs in ok: print("  %-62s %s %s"%(n,'ok   ' if c else 'FAILS',', '.join('%.6g < %.6g'%x for x in prs[0]) if prs else ''))
    print("ALL CONDITIONS HOLD:",all(x[1] for x in ok))
