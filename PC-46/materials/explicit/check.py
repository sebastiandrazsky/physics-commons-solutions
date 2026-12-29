# Checks for explicit.md. [B ..] = formula of proof.md.  Part 1: proven bounds (ball arithmetic), comparison of consts.py with consts2.py, exact identities.  Part 2: exact rational tests.  Part 3: floating-point tests of formulas.
# Every test has a control that must fail, except the comparison with the bounds in T7, where none is meaningful. Parts 2 and 3 are tests, not parts of the proof.    usage: check.py
import mpmath as mp, random, sys, runpy, io, contextlib
from fractions import Fraction as Q
from rows import *
import prof, consts, consts2, ast
from flint import arb
bad=0
def rec(name,val,tol,ctrl,cmin=None):
    global bad
    cmin=1e3*tol if cmin is None else cmin; good=val<tol and ctrl>cmin; bad+=not good
    print('%-34s'%name,'value %8.1e'%float(val),' control %8.1e'%float(ctrl),'ok' if good else 'FAILED')
def flag(name,val,ctrl):
    global bad
    good=bool(val) and not ctrl; bad+=not good; print('%-60s'%name,'holds:',bool(val),' control holds:',bool(ctrl),'' if good else 'FAILED')
# ---- Part 1
with contextlib.redirect_stdout(io.StringIO()): runpy.run_path('prof.py',run_name='__main__')     # raises an error if a fact of Section 3 fails
print('Section 3: all assertions of prof.py hold')
P=consts.PAR
r=[consts.run(j,P,False) for j in(Q(1,2),Q(1))]; w=consts.run(Q(1,2),dict(P,nu0='1e-45'),False)
flag('conditions (C1)-(C17), a/M=1/2 and 1; control nu_0=1e-45',all(x[0] for x in r),w[0])
c=consts.cover('0.5','1',32); w=consts.cover('0.5','1',4,dict(P,R0='2e16'))
flag('the same for all a/M in [1/2,1]; control R_0=2e16',c[0],w[0]); print('   largest admissible e_* on [1/2,1]: 10^%.2f'%c[1])
d=consts.cover('0.5','1',32,dict(P,nu0='1e-46')); w=consts.cover('0.5','1',4,dict(P,nu0='1e-45')); flag('the same for all a/M in [1/2,1] at e=1e-92; control e=1e-90',d[0],w[0])
w=consts.run(Q(1),dict(P,rb='0.007'),False); flag('the same, a/M=1; control rho_b=0.007',r[1][0],w[0])
c=consts.cover('0.5','1',32,dict(P,fCM=25)); d=consts.cover('0.5','1',32,dict(P,fCS=100)); w=consts.cover('0.5','1',4,dict(P,fCS=150))
flag('margin: C_M times 25, C_S times 100; control C_S times 150',c[0] and d[0],w[0])
flag('Lemma 10.1 (iii): e^(1/36)(22.5/e)^(5/2)<=203; control 202',(arb(1)/36-arb("2.5")).exp()*arb("22.5")**arb("2.5")<203,(arb(1)/36-arb("2.5")).exp()*arb("22.5")**arb("2.5")<202)
# consts.py against consts2.py: every bound and every quotient, relative tolerance 1e-40. Control: changed programs must give a difference
def differs(X,Y): return set(X)!=set(Y) or any(not abs(arb(X[k])-arb(Y[k]))<abs(arb(Y[k]))*arb("1e-40") for k in Y)
J_=[arb(1)/2,arb(5)/8,arb(1)]; REF=[]; same=[]
for J in J_: consts2.run(J); REF.append(dict(consts2.ALL)); consts.run(J,P,False); same.append(not differs(consts.ALL,REF[-1]))
src=open('consts.py').read()
def changed(code): # does the comparison at a/M=1 notice the changed program?
    ns={'__name__':'changed'}
    try: exec(code,ns); ns['run'](J_[-1],ns['PAR'],False); return differs(ns['ALL'],REF[-1])
    except (AssertionError,ZeroDivisionError,ValueError,IndexError,TypeError): return True
plant=[('A("2.32")*l','A("1.32")*l'),('cV*(2*core+f+S)','cN*(core+f+S)'),('A("3.6")*Lam*R0*Lb','A("0.36")*Lam*R0*Lb'),('A("1.8")*Lb+A("3.6")','A("0.8")*Lb+A("1.6")')]
assert all(src.count(a)==1 for a,b in plant)
flag('consts.py = consts2.py, %d numbers; control 4 planted errors'%len(REF[0]),all(same),not all(changed(src.replace(a,b)) for a,b in plant))
tree=ast.parse(src); nums=[]
def walk(n):
    if isinstance(n,ast.If) and ast.unparse(n.test)=='show': return
    if isinstance(n,ast.Constant) and not isinstance(n.value,bool):
        if isinstance(n.value,int): nums.append(n)
        elif isinstance(n.value,str) and n.value.replace('.','',1).replace('-','',1).isdigit(): nums.append(n)
    for c in ast.iter_child_nodes(n): walk(c)
for f in tree.body:
    if isinstance(f,ast.FunctionDef) and f.name in('sumG','run'): walk(f)
miss=[]
for n in nums:
    v=n.value; n.value=v+1 if isinstance(v,int) else repr(float(v)*1.01)
    if not changed(compile(tree,'changed','exec')): miss.append((n.lineno,v))
    n.value=v
bad+=len(miss)>16; print('   every number in consts.py changed once: %d changes, %d noticed, not noticed (line, number):'%(len(nums),len(nums)-len(miss)),miss)
import exact
x=exact.identities(); w=exact.identities(1); flag('rows.py = [B 4.4], [B 2.5], exact identities (6)',all(x),any(w))
x=exact.orders(); w=exact.orders(1); flag('Lemma 2.1, exact, j a symbol (6+6 rows)',all(x[0]+x[1]),any(w[0]+w[1]))
# ---- Part 2: the rows as power series in e with exact rational coefficients at random rational arguments
class Ser:
    N=8
    def __init__(s,c): s.c=(list(c)+[Q(0)]*s.N)[:s.N]
    def _o(s,o): return o if isinstance(o,Ser) else Ser([Q(o)])
    def __add__(s,o): return Ser([a+b for a,b in zip(s.c,s._o(o).c)])
    __radd__=__add__
    def __neg__(s): return Ser([-a for a in s.c])
    def __sub__(s,o): return s+(-s._o(o))
    def __rsub__(s,o): return s._o(o)-s
    def __mul__(s,o):
        o=s._o(o); return Ser([sum(s.c[i]*o.c[k-i] for i in range(k+1)) for k in range(s.N)])
    __rmul__=__mul__
    def __pow__(s,k):
        r=Ser([Q(1)])
        for _ in range(k): r=r*s
        return r
class ExOps:
    def c(s,x): return Ser([Q(x)])
    def _f(s,x,a0,co):      # sum co(k) z^k, z=x-a0 without constant term
        z=x-a0; assert z.c[0]==0; r=Ser([co(0)]); p=Ser([Q(1)])
        for k in range(1,Ser.N): p=p*z; r=r+p*co(k)
        return r
    def exp(s,x):
        def f(k):
            r=Q(1)
            for i in range(1,k+1): r/=i
            return r
        return s._f(x,0,f)
    def inv(s,x): return s._f(x,1,lambda k:Q((-1)**k))
    def ln(s,x): return s._f(x,1,lambda k:Q(0) if k==0 else Q((-1)**(k+1),k))
    def sqrt(s,x):
        def f(k):
            r=Q(1)
            for i in range(k): r=r*(Q(1,2)-i)/(i+1)
            return r
        return s._f(x,1,f)
random.seed(4); rr=lambda:Q(random.randint(-40,40),random.randint(7,23)); X_=ExOps(); S1=lambda q:Ser([q])
for tr in range(3):
    nm=('chi','al','b','u'); a={k:S1(rr()) for k in('chi','al','b','kap','u','tau','L1','Lp','B','Bp','J1','I2','rho','y','H1','H2','Hs','Hs2','dh','dhb','Bs','X')}; a['e']=Ser([Q(0),Q(1)])
    g={(i,k):S1(rr()) for i in nm for k in nm}; f_={i:S1(rr()) for i in nm}; d_={i:S1(rr()) for i in nm}
    a['gr']=lambda x,z:g[min((x,z),(z,x))]; a['fl']=lambda x:f_[x]; a['rd']=lambda x:d_[x]
    def orders(G,G0,KK): # number of wrong coefficients: below order k, and at order k
        return sum(sum(x!=0 for x in u.c[:k])+(u.c[k]!=v.c[0]) for u,v,k in zip(G,G0,KK))
    G=interior(X_,a);G0=interior0(X_,a); n1=orders(G,G0,KI); T=Q(random.randint(2,9),random.randint(10,17)); a['T'],a['Ti'],a['iw'],a['y']=[S1(q) for q in(T,1/T,1/(1-T),-(T-2+1/T)/4)]
    j=random.choice([Q(1,2),Q(1),Q(3,4)]); H=surface(X_,a,j);H0=surface0(X_,a,j); n2=orders(H,H0,KS); pr=pressure(X_,a).c[:2]
    H0[2]=H0[2]+Q(1,100)
    rec('X%d Lemma 2.1 exactly, a/M=%s'%(tr,j),n1+n2+sum(x!=0 for x in pr),0.5,orders(H,H0,KS),0.5)
# ---- Part 3
mp.mp.dps=60
def args(e,seed,bad=0):
    random.seed(seed); r=lambda:mp.mpf(random.uniform(-1.5,1.5)); a={k:r() for k in('chi','al','b','kap','u','tau','L1','Lp','B','Bp','J1','I2')}
    a['rho']=mp.mpf('0.7');a['y']=mp.mpf('0.3');a['e']=e
    g={}
    names=('chi','al','b','u')
    for i in names:
        for k in names: g[(i,k)]=g.get((k,i),r())
    f={n:r() for n in names}; d={n:r() for n in names}
    a['gr']=lambda x,z:g[(x,z)]; a['fl']=lambda x:f[x]; a['rd']=lambda x:d[x]
    # I1 = sqrt(that)+e^2 J1 with free J1
    T=mp.expjpi(mp.mpf('0.37')); a['T']=T;a['Ti']=1/T;a['iw']=1/(1-T)
    for k in('H1','H2','Hs','Hs2','dh','dhb','Bs','X'): a[k]=r()
    if bad: a['bad']=1
    return a
O=Num(mp); pi=mp.pi
def direct(a):
    e=a['e'];rho,y=a['rho'],a['y'];vp=mp.sqrt(y); chi,al,b,kap,u,tau=[a[k] for k in('chi','al','b','kap','u','tau')]
    L1,Lp,B,Bp,J1,I2=[a[k] for k in('L1','Lp','B','Bp','J1','I2')];gr,fl,rd=a['gr'],a['fl'],a['rd']
    sg=1-mp.mpf(16)/5*e; es=3*e/(4*pi)*sg; c0=mp.sqrt(3*e/(4*pi))*e; th=mp.exp(-2*e)*(1+e**3*tau); q=mp.sqrt(th+2*e*e*B); s=y*chi
    U=e*(rho-3)/2+e**2*(mp.mpf(9)/10*rho-mp.mpf(9)/20*rho**2-mp.mpf(9)/20)+e**3*u; dU=e/2+e**2*(mp.mpf(9)/10)*(1-rho)
    b1=mp.mpf(3)/4*rho-rho**2/4; db=mp.mpf(3)/4-rho/2; R=1+e*e*(b1+b); Y=vp*R; F=mp.exp(2*U); k=e*e*(b1+kap); m=mp.exp(2*k)/F; om=e*e*y*al
    wt=-mp.sqrt(es)*q; wf=c0*s*L1; Wt=c0*(-mp.sqrt(es))*s*(mp.sqrt(th)+e*e*J1); Wf=c0*c0*s*s*I2
    wtp=-mp.sqrt(es)*e*e*Bp/q/c0; wfp=Lp
    Gtt=-1/F+F*om**2/Y**2;Gtf=F*om/Y**2;Gff=F/Y**2
    ip=lambda x,z:Gtt*x[0]*z[0]+Gtf*(x[0]*z[1]+x[1]*z[0])+Gff*x[1]*z[1]
    w=(wt,wf);W=(Wt,Wf);wp=(wtp,wfp)
    Stt=8*pi*wt**2-4*pi*es*F-128*pi**2*Wt**2/Y**2
    # gradients
    gUU=dU**2*4*rho+2*dU*e**3*2*rd('u')+e**6*gr('u','u')
    glnRU=(e*e*(db*dU*4*rho+db*e**3*2*rd('u')+dU*2*rd('b')+e**3*gr('b','u')))/R
    glnR=lambda f:e*e*(db*2*rd(f)+gr('b',f))/R
    lnRf=e*e*(2*db+fl('b'))/R
    dom2=e**4*(y*y*gr('al','al')+4*y*al*y*fl('al')+4*y*al*al)   # |grad(y al)|^2
    dps2=c0**2*(y*y*gr('chi','chi')+4*y*chi*y*fl('chi')+4*y*chi*chi)
    gf=4*(2*dU+e**3*fl('u'))-lnRf; galg=4*(dU*2*rd('al')+e**3*gr('al','u'))-glnR('al')
    F1=-glnR('chi')-2*chi*lnRf+(m*y*R**2*ip(w,wp)-16*pi*m*ip(w,W))/(c0*y)
    F2=galg+2*al*gf+16*pi*m/(e*e*F*y)*(wt*(wf+om*wt)-16*pi*Wt*(Wf+om*Wt)/Y**2)
    F3=(e*e*(6-6*rho)+8*pi*m*R*(ip(w,w)+es)-128*pi**2*m*ip(W,W)/(y*R))/e**2
    F4=(e*e*2*(3-4*rho)-2*m/F*Stt+F**2*dom2/(2*Y**2)+2*gUU+8*pi*dps2/Y**2-8*pi*m*ip(w,w)+384*pi**2*m*ip(W,W)/Y**2)/e**2
    F5=(3*e+e*e*(mp.mpf(27)/5-9*rho)+glnRU+F**2*dom2/(2*Y**2)-m/F*Stt)/e**3
    return [F1,F2,F3,F4,F5]
a=args(mp.mpf('0.03'),11); G=interior(O,a); d1=max(abs(G[i]/a['e']**KI[i]-x) for i,x in enumerate(direct(a)))
a['b']+=mp.mpf('1e-3'); rec('E1 interior rows = [B 4.4]',d1,1e-50,max(abs(G[i]/a['e']**KI[i]-x) for i,x in enumerate(direct(a))))
# surface: genuine functions h, h* with h*(1/z)=h*(z)
def kerr(a1,b1,e,j):
    M=e;aa=j*e;YW2=-(a1-b1)**2/4;z2=((a1+b1)/2)**2;c2=M*M-aa*aa;R2=a1*b1
    X2=(R2+c2+mp.sqrt((R2+c2)**2-4*c2*z2))/2;X=mp.sqrt(X2);y2=z2/X2
    FK=(X2-M*M+aa*aa*y2)/((X+M)**2+aa*aa*y2); om=-2*M*aa*(X+M)*(1-y2)/(X2-M*M+aa*aa*y2); k=mp.log((X2-M*M+aa*aa*y2)/(X2-c2*y2))/2
    return mp.log(FK)/2,om,k
e=mp.mpf('0.02'); hc=[mp.mpf('0.3'),mp.mpf('-0.2'),mp.mpf('0.15')]
H=lambda q:sum(c*q**i for i,c in enumerate(hc))
Bst=lambda T:mp.mpf('0.4')+mp.mpf('0.1')*(T+1/T)          # symmetric B*
# h*(z)=z*HS(T), (1-2k)HS_k = [(1-T)B*]_k
co={-1:0.1,0:0.4,1:0.1}; co={k:mp.mpf(str(v)) for k,v in co.items()}; pr={}
for k,v in co.items(): pr[k]=pr.get(k,0)+v; pr[k+1]=pr.get(k+1,0)-v
HSc={k:v/(1-2*k) for k,v in pr.items()}; HS=lambda T:sum(v*T**k for k,v in HSc.items())
h=lambda z:z*H(z*z); hs=lambda z:z*HS(z**-2)
f=lambda z:z+e*e*(mp.mpf(3)/4*z+1/(4*z)+h(z)+hs(z))
z=mp.expjpi(mp.mpf('0.31')); zb=1/z; T=z**-2
rec('E2 h*(1/z)=h*(z)',abs(hs(1/z)-hs(z)),1e-50,abs(hs(1/z)+hs(z)))
for j in(Q(1,2),Q(1)):
    J=mp.mpf(j.numerator)/j.denominator
    a={'e':e,'T':T,'Ti':1/T,'iw':1/(1-T),'H1':H(z*z),'H2':H(zb*zb),'Hs':HS(T),'Hs2':HS(1/T),'dh':mp.diff(h,z),'dhb':mp.diff(h,zb),'Bs':Bst(T),
       'u':mp.mpf('.2'),'al':mp.mpf('.7'),'kap':mp.mpf('-.4'),'X':mp.mpf('1.1'),'tau':mp.mpf('.6'),'y':-(T-2+1/T)/4}
    G=surface(O,a,j)
    w=lambda z,zb:-(z-zb)**2/4
    AK=lambda z:kerr(f(z),f(zb),e,J)[1]/w(z,zb)/e**2; UU=lambda z:kerr(f(z),f(zb),e,J)[0]
    kk=kerr(f(z),f(zb),e,J)[2]+(mp.log(mp.diff(f,z))+mp.log(mp.diff(f,zb)))/2-e*e/2
    # p_S row directly
    U=-e+e**3*a['u'];F=mp.exp(2*U);Rf=(f(z)-f(zb))/(z-zb);m=mp.exp(2*e*e*(mp.mpf(1)/2+a['kap']))/F;th=mp.exp(-2*e)*(1+e**3*a['tau']);sg=1-mp.mpf(16)/5*e
    s5=sg*(th/F-1-e**4*F*a['y']*a['al']**2*th/Rf**2)-e**3*a['y']*a['X']**2/(m*Rf**2)
    D=[AK(z),z*mp.diff(AK,z),UU(z)+e,z*mp.diff(UU,z)-e/2,kk,s5]
    rec('E3 surface rows, a/M=%s'%j,max(abs(p-q) for p,q in zip(G,D)),1e-50,min(abs(p-q*(1+mp.mpf(1)/1000)) for p,q in zip(G,D)),1e-12)

# 11.1: arguments of inverses, roots, logarithms of the rows at points of S, also near T=1. Control: values of h at zeta and at its conjugate that do not belong together
class Rec(Num):
    def _r(s,x): s.m=max(s.m,abs(x-1)); return x
    def inv(s,x): return 1/s._r(x)
    def sqrt(s,x): return s.mp.sqrt(s._r(x))
    def ln(s,x): return s.mp.log(s._r(x))
def largest(shift,e=mp.mpf(10)**-6):
    r=0
    for th in('0.31','0.1','1e-3','1e-10'):
        z=mp.expjpi(mp.mpf(th)); zb=1/z; T=z**-2; O_=Rec(mp); O_.m=mp.mpf(0)
        surface(O_,{'e':e,'T':T,'Ti':1/T,'iw':1/(1-T),'H1':H(z*z),'H2':H(zb*zb)+shift,'Hs':HS(T),'Hs2':HS(1/T),'dh':mp.diff(h,z),'dhb':mp.diff(h,zb),'Bs':Bst(T),'u':mp.mpf('.2'),'al':mp.mpf('.7'),'kap':mp.mpf('-.4'),'X':mp.mpf('1.1'),'tau':mp.mpf('.6'),'y':-(T-2+1/T)/4},Q(1,2)); r=max(r,O_.m)
    return r/(10*e)
rec('E5 arguments on S, |z|/(10 e)',largest(0),1,largest(1),1)

# pressure against (2.5)
a=args(mp.mpf('0.03'),11); e=a['e']; y=a['y'];rho=a['rho']; sg=1-mp.mpf(16)/5*e; es=3*e/(4*pi)*sg; c0=mp.sqrt(3*e/(4*pi))*e
th=mp.exp(-2*e)*(1+e**3*a['tau']); q=mp.sqrt(th+2*e*e*a['B']); U=e*(rho-3)/2+e**2*(mp.mpf(9)/10*rho-mp.mpf(9)/20*rho**2-mp.mpf(9)/20)+e**3*a['u']
R=1+e*e*(mp.mpf(3)/4*rho-rho**2/4+a['b']);F=mp.exp(2*U);m=mp.exp(2*e*e*(mp.mpf(3)/4*rho-rho**2/4+a['kap']))/F;om=e*e*y*a['al'];Y2=y*R*R
wt=-mp.sqrt(es)*q;wf=c0*y*a['chi']*a['L1']
ww=(-1/F+F*om**2/Y2)*wt**2+2*F*om/Y2*wt*wf+F/Y2*wf**2
gp=c0**2*(y*y*a['gr']('chi','chi')+4*y*y*a['chi']*a['fl']('chi')+4*y*a['chi']**2)
p2=-(ww+gp/(m*Y2)+es)/es
rec('E4 pressure formula',abs(p2-e*(1-rho)-pressure(O,a)),1e-50,abs(p2-pressure(O,a)))
mp.mp.dps=40
f2=lambda a:mp.mpf(a.mid().str(35,radius=False))
lam=f2(prof.lam); t=lam**2/4
Phi=lambda b,x:mp.hyp0f1(b,-x)
G=lambda r:1-Phi(mp.mpf(5)/2,t*r)/Phi(mp.mpf(5)/2,t)
def ops(F,z,zb,nu,h=mp.mpf(10)**-9):
    d1=lambda a,b:(F(a+h,b)-F(a-h,b))/(2*h); d2=lambda a,b:(F(a,b+h)-F(a,b-h))/(2*h)
    m=(d1(z,zb+h)-d1(z,zb-h))/(2*h); V=z*d1(z,zb);Vb=zb*d2(z,zb)
    flat=-2*(d1(z,zb)-d2(z,zb))/(z-zb)         # varpi^{-1} d_varpi
    return V,Vb,4*m+2*nu*flat,flat             # Lap_n=4 d dbar+((n-2)/varpi) d_varpi, n-2=2nu
random.seed(1); F=lambda z,zb:mp.exp(z*zb/3)*(1+(z**2+zb**2)/5+(z**4+zb**4)/7)
rho=mp.mpf('.6');T=mp.mpc(2.3,.7);z=1/mp.sqrt(T);zb=rho/z;w=zb/z
for nu in(0,mp.mpf(1)/2,1,mp.mpf(3)/2):
    V,Vb,Lp,fl=ops(F,z,zb,nu); D=(V-Vb)/(w-1)
    rec('T0 (1.2) flat, nu=%s'%nu,abs(fl-2/rho*(V+D)),1e-15,abs(fl-2/rho*V))
    # path: ell, g functions of tau; eta(x) with x eta'=c
    ell=lambda ta:mp.mpf('.03')/ta+mp.mpf('.02')*ta; g=lambda ta:mp.mpf('.05')*ta-mp.mpf('.04')/ta**2; c=mp.mpf('-1.19')
    eta=lambda x:c*mp.log(x); X=mp.mpf('.7'); ta=mp.mpc('1.4','.5')
    pt=lambda x,ta:(x*mp.exp(eta(x)*ell(ta)),ta*mp.exp(g(ta)))
    zz=lambda r,T:(1/mp.sqrt(T),r*mp.sqrt(T))
    hh=mp.mpf(10)**-9
    val=lambda x,ta,i:ops(F,*zz(*pt(x,ta)),nu)[i]; Fh=lambda x,ta:F(*zz(*pt(x,ta)))
    r,TT=pt(X,ta); V,Vb,Lp,fl=ops(F,*zz(r,TT),nu); D=(V-Vb)/(r*TT-1)
    dx=lambda f:(f(X+hh)-f(X-hh))/(2*hh); dt=lambda f:ta*(f(ta+hh)-f(ta-hh))/(2*hh)
    ld,gd=dt(ell),dt(g); k1=c*ell(ta)-2*eta(X)*ld-gd
    e1=X*dx(lambda x:Fh(x,ta))-2*dt(lambda q:Fh(X,q))-(V+k1*Vb+gd*V)
    rn=lambda x:pt(x,ta)[0]
    e2=dx(lambda x:rn(x)**nu*val(x,ta,0))-r**nu*dx(rn)/4*(Lp-4*nu/r*D)
    rec('T1 (4.2),(4.3), nu=%s'%nu,max(abs(e1),abs(e2)),1e-15,abs(e1+gd*V))
# T2
nu=mp.mpf(3)/2; g3=lambda r:mp.exp(r)
FF=lambda z,zb:g3(z*zb)*(z**6+zb**6)
V,Vb,Lp,_=ops(FF,z,zb,nu); cm=lambda m:(z**(2*m)+zb**(2*m)) if m else mp.mpf(1)
rhs=4*(rho*g3(rho)+(2*3+1+nu)*g3(rho))*cm(3)-8*nu*sum(3*rho**(3-1-m)*g3(rho)*cm(m) for m in range(3))
rec('T2 (4.4)',abs(Lp-rhs),1e-10,abs(Lp-rhs-8*nu*3*g3(rho)*cm(2)))
# T3: base state
for j in(mp.mpf('.5'),mp.mpf(1)):
    A=5*j/(2*lam); X02=A**2*(144*lam**2/175-16)
    # v_0=g0(rho)+g1(rho)c_1 by power series: 4(rho g''+(2m+3/2)g')=S_m + coupling(8 nu=4, m=0 gets +4 g1)
    K=60; Gk=[-(-t)**k/(mp.factorial(k)*mp.rf(mp.mpf(5)/2,k))/Phi(mp.mpf(5)/2,t) for k in range(K)]; Gk[0]+=1
    # y=-(c_1-2rho)/4
    S1=[-3*lam**2*A**2*x for x in Gk]; S0=[mp.mpf(0)]*(K+1)
    for k in range(K): S0[k+1]+=6*lam**2*A**2*Gk[k]
    for k,v in((0,-mp.mpf(27)/5),(1,-mp.mpf(117)/5),(2,mp.mpf(181)/10)): S0[k]+=v
    def solve(S,m,nu,bv):
        a=[mp.mpf(0)]+[S[i]/(4*(i+1)*(i+2*m+1+nu)) for i in range(len(S))]; a[0]=bv-sum(a); return a
    h=mp.mpf(1)/2; g1=solve(S1,1,h,3*j*j/8)
    S0c=[S0[k]+(4*g1[k] if k<len(g1) else 0) for k in range(K+1)]
    g0=solve(S0c,0,h,mp.mpf(2)/3-j*j/2+3*j*j/4)
    pol=lambda a,r:mp.polyval(a[::-1],r)
    v0=lambda z,zb:pol(g0,z*zb)+pol(g1,z*zb)*(z*z+zb*zb)
    gg0=lambda r:-mp.mpf(27)/5-mp.mpf(117)/5*r+mp.mpf(181)/10*r*r
    y=lambda z,zb:-(z-zb)**2/4
    V,Vb,Lp,_=ops(v0,z,zb,h); vq=abs(Lp-12*lam**2*A**2*y(z,zb)*G(z*zb)-gg0(z*zb))
    h03=(X02-3*j*j)/4; h01=h03/3-(10*j*j-mp.mpf(27)/15-mp.mpf(117)/25+mp.mpf(181)/70+h)/3
    hf=lambda z:h01*z+h03*z**3; al0=lambda z,zb:12*lam*A*((z*zb-1)/10-G(z*zb)/lam**2)-2*j; ch=lambda z,zb:A*G(z*zb)
    u0=lambda z,zb:(zb*hf(z)+z*hf(zb))/2+v0(z,zb); b0=lambda z,zb:(hf(z)-hf(zb))/(z-zb); k0=lambda z,zb:(mp.diff(hf,z)+mp.diff(hf,zb))/2
    s=y(z,zb)*ch(z,zb)
    r1=ops(ch,z,zb,mp.mpf(3)/2)[2]+lam**2*ch(z,zb)-lam**2*A; r2=ops(al0,z,zb,mp.mpf(3)/2)[2]-12*lam*ch(z,zb)
    r3=ops(b0,z,zb,1)[2]; r4=ops(k0,z,zb,0)[2]; oo=ops(b0,z,zb,1); r5=ops(u0,z,zb,h)[2]-6*k0(z,zb)-12*lam**2*A*s+oo[0]+oo[1]-gg0(z*zb)
    vq=max([vq]+[abs(x) for x in(r1,r2,r3,r4,r5)])
    zs=mp.expjpi(mp.mpf('.21'))*mp.mpf('1.1'); zc=1/zs; TS=zs**-2
    Hh=lambda q:h01+h03*q
    O=Num(mp); a={'T':TS,'Ti':1/TS,'H1':Hh(1/TS),'H2':Hh(TS),'Hs':0,'Hs2':0,'Bs':0,'dh':mp.diff(hf,zs),'dhb':mp.diff(hf,zc),'y':y(zs,zc),
       'u':u0(zs,zc),'tau':2*u0(mp.mpf(1),mp.mpf(1)),'X':mp.sqrt(X02)}
    rr=surface0(O,a,Q(1,2) if j<1 else Q(1)); lhs=[al0(zs,zc),ops(al0,zs,zc,0)[0],u0(zs,zc),ops(u0,zs,zc,0)[0],k0(zs,zc)]
    rec('T3 base state, a/M=%s'%mp.nstr(j,3),max([vq,abs(rr[5])]+[abs(x-w) for x,w in zip(lhs,rr)]),1e-12,abs(lhs[3]-rr[3]-mp.mpf('.001')))
mp.mp.dps=30
f2=lambda a:mp.mpf(a.mid().str(28,radius=False))
lam=f2(prof.lam);t=lam**2/4;Phi=lambda b,x:mp.hyp0f1(b,-x);G=lambda r:1-Phi(mp.mpf(5)/2,t*r)/Phi(mp.mpf(5)/2,t);Ms=f2(prof.Ms);m=lambda x:x*x*G(x)/Ms
A=mp.mpf('.3'); hf=mp.mpf(3)/2
for n in(0,2):
    E,be=mp.mpf('.7'),mp.mpf('-.4'); xb=mp.mpf('.2')
    phi=lambda x:Phi(2*n+mp.mpf(5)/2,t*x); dphi=lambda x:-t/(2*n+mp.mpf(5)/2)*Phi(2*n+mp.mpf(7)/2,t*x)
    e1=lambda x:mp.mpf('.3')*x if x>xb else mp.mpf(0); e2=lambda x:mp.cos(x)*mp.mpf('.5')*x**(2*n); ea=lambda x:mp.mpf('.2')*x**(2*n)*mp.sin(x+1)
    # chi=x^{2n}g: integrate x chi'-2n chi=V+e1, 4V'+6V/x+lam^2 chi=be m^n-(n+2)lam A G E m^n+e2 ; alpha with 4Va'+6Va/x=12 lam chi+12 A G E m^n+ea
    rhs=lambda x,Y:[(2*n*Y[0]+Y[1]+e1(x))/x,(be*m(x)**n-(n+2)*lam*A*G(x)*E*m(x)**n+e2(x)-lam**2*Y[0]-6*Y[1]/x)/4,(12*lam*Y[0]+12*A*G(x)*E*m(x)**n+ea(x)-6*Y[2]/x)/4]
    def rk(Y,a,b,N=1500):
        # variable s=ln x, RK4; also accumulates integrals
        import math
        h=mp.log(b/a)/N; s=mp.log(a)
        f=lambda s,Z:(lambda x:[x*v for v in rhs(x,Z[:3])]+[x*x**hf*(be*m(x)**n-(n+2)*lam*A*G(x)*E*m(x)**n+e2(x))*phi(x)-x*4*x**hf*dphi(x)*e1(x), x*x**hf*(e2(x)+lam/12*ea(x)), x*x**hf*m(x)**n, x*x**hf*G(x)*m(x)**n])(mp.exp(s))
        Z=list(Y)
        for i in range(N):
            k1=f(s,Z);k2=f(s+h/2,[z+h/2*k for z,k in zip(Z,k1)]);k3=f(s+h/2,[z+h/2*k for z,k in zip(Z,k2)]);k4=f(s+h,[z+h*k for z,k in zip(Z,k3)])
            Z=[z+h/6*(a1+2*b1+2*c1+d1) for z,a1,b1,c1,d1 in zip(Z,k1,k2,k3,k4)]; s+=h
        return Z
    a0=mp.mpf('1e-4'); g0=mp.mpf('.6'); r0=(be*(1 if n==0 else 0)+(-(n+2)*lam*A*G(0)*E if n==0 else 0)+(e2(a0)/a0**(2*n)))
    if n==0: r0=be-2*lam*A*G(0)*E+mp.mpf('.5')
    else: r0=be*(G(0)/Ms)**n-(n+2)*lam*A*G(0)*E*(G(0)/Ms)**n+mp.mpf('.5')
    g1=(r0-lam**2*g0)/(4*(2*n+hf+1)); ra=12*lam*g0+(12*A*G(0)*E*(G(0)/Ms)**n)+mp.mpf('.2')*mp.sin(1); ga1=ra/(4*(2*n+hf+1))
    Z=rk([a0**(2*n)*(g0+g1*a0),a0**(2*n+1)*g1,a0**(2*n+1)*ga1,0,0,0,0],a0,xb)
    jc,jv,ja=mp.mpf('.05'),mp.mpf('-.03'),mp.mpf('.02'); Z2=list(Z);Z2[0]+=jc;Z2[1]+=jv;Z2[2]+=ja
    W=rk(Z2,xb,mp.mpf(1))
    lhs1=W[3]; r1=4*W[1]*phi(1)-4*dphi(1)*W[0]-4*xb**hf*phi(xb)*jv+4*xb**(hf+1)*dphi(xb)*jc
    J,I=W[5],W[6]; lhs2=J*be-(n+1)*lam*A*I*E; r2=4*W[1]+lam/3*W[2]-4*xb**hf*(jv+lam/12*ja)-W[4]
    rec('T6 (7.2),(7.3), n=%d'%n,max(abs(lhs1-r1),abs(lhs2-r2)),1e-7,min(abs(lhs1-r1-4*xb**hf*phi(xb)*jv),abs(lhs2-r2-lam*A*I*E)))
# T7: the bounds of Section 7 for the leading linear problem at the explicit state, solved in the basis c_m with random data
mp.mp.dps=60; KT=60; R=mp.mpf(P['R0']); hf=mp.mpf(1)/2
_,C=consts.run(Q(1),dict(P,want=1),False)[:2]; lam=mp.mpf(prof.lam.mid().str(50,radius=False)); t=lam**2/4; A=5/(2*lam); Mst=mp.mpf(prof.Ms.mid().str(50,radius=False)); Zc=4*mp.mpf(P['rb'])**2*R
ps=lambda b:[(-t)**k/(mp.factorial(k)*mp.rf(b,k)) for k in range(KT)]
Gs=[-x/mp.fsum(ps(mp.mpf(5)/2)) for x in ps(mp.mpf(5)/2)]; Gs[0]+=1
mul=lambda a,b:[mp.fsum(a[i]*b[k-i] for i in range(k+1)) for k in range(KT)]
sh=lambda a,n:([mp.mpf(0)]*n+list(a))[:KT]; add=lambda a,b,c=1:[x+c*y for x,y in zip(a,b)]; zero=[mp.mpf(0)]*KT
def times_c1(F):                                  # F=sum F[m](rho) c_m, times c_1-2 rho
    H=[zero]*(len(F)+1)
    for m,g in enumerate(F):
        H[m]=add(H[m],sh(g,1),-2)
        if m==0: H[1]=add(H[1],g)
        else: H[m+1]=add(H[m+1],g); H[m-1]=add(H[m-1],sh(g,2),2 if m==1 else 1)
    return H
def solve(S,q,bv):                                # Lap_5 F+q F=S, F=bv on S
    F=[None]*len(S)
    for m in reversed(range(len(S))):
        r=list(S[m])
        for k in range(m+1,len(S)): r=add(r,sh(F[k],k-1-m),12*k)
        def ser(a0,r):
            a=[mp.mpf(a0)]
            for i in range(KT-1): a.append((r[i]-q*a[i])/(4*(i+1)*(i+2*m+5*hf)))
            return a
        p=ser(0,r); h=ser(1,zero); F[m]=add(p,h,(bv[m]-mp.fsum(p))/mp.fsum(h))
    return F
VS=lambda F:[mp.fsum(i*x for i,x in enumerate(F[m]))+(m*mp.fsum(F[m])) for m in range(len(F))]   # symmetric part of V_F on S
random.seed(9); worst=[mp.mpf(0)]*3; nn=4
pw=[[Gs and add(zero,[mp.mpf(1)]+zero[1:])]]
for n in range(1,nn): pw.append([mul(g,[x/Mst for x in Gs]) for g in times_c1(pw[-1])])               # (-s/Lambda)^n
pad=lambda F:F+[zero]*(nn-len(F))
def fields(E,b,r1,r2):
    S=[list(x) for x in r1]
    for n in range(nn):
        for m,g in enumerate(pw[n]): S[m]=add(add(S[m],g,b[n]),mul(g,Gs),-lam*A*(n+2)*E[n])
    chi=solve(S,lam**2,[0]*nn); S2=[add(x,c,12*lam) for x,c in zip(r2,chi)]
    for n in range(nn):
        for m,g in enumerate(pw[n]): S2[m]=add(S2[m],mul(g,Gs),12*A*E[n])
    return chi,solve(S2,0,[0]*nn)
z4=[zero]*nn; base=[]
for i in range(2*nn):
    u=[1 if k==i else 0 for k in range(2*nn)]; c,al=fields(u[:nn],u[nn:],z4,z4); base.append(VS(c)+VS(al))
for tr in range(4):
    top=tr; wt=lambda m,a:1/(R**m*(1+m)**a*2*(top+1))  # data only in the harmonics m<=top, each norm <=1
    d1=[random.choice((-1,1))*wt(m,hf)*(m<=top) for m in range(nn)]; d3=[random.choice((-1,1))*wt(m,3*hf)*(m<=top) for m in range(nn)]
    # r1=sum c0 rho^i c_m, |.|<=1 on the path and in the core
    r1=[sh([random.choice((-1,1))*wt(m,hf)/4*(m<=top)]+zero[1:],1) for m in range(nn)]; r2=[sh([random.choice((-1,1))*wt(m,3*hf)/4*(m<=top)]+zero[1:],1) for m in range(nn)]
    c,al=fields([0]*nn,[0]*nn,r1,r2); rhs=[x-y for x,y in zip(d1+d3,VS(c)+VS(al))]
    sc=[R**(i%nn) for i in range(2*nn)]                     # scaling of rows and columns
    M_=mp.matrix(2*nn,2*nn)
    for i in range(2*nn):
        for k in range(2*nn): M_[i,k]=base[k][i]*sc[i]/sc[k]
    x=mp.lu_solve(M_,mp.matrix([v*w for v,w in zip(rhs,sc)])); E=[x[i]/sc[i] for i in range(nn)]; b=[x[nn+i]/sc[nn+i] for i in range(nn)]
    c,al=fields(E,b,r1,r2); rs_=max(abs(v-w)*q for v,w,q in zip(d1+d3,VS(c)+VS(al),sc))
    cp,ap=fields([E[0]*mp.mpf('1.01')]+E[1:],b,r1,r2); rec('T7 rows (S1),(S2) solved, trial %d'%tr,rs_,1e-20,max(abs(v-w)*q for v,w,q in zip(d1+d3,VS(cp)+VS(ap),sc)))
    e_=mp.fsum(abs(E[k])*R**k*(1+k) for k in range(nn)); b_=mp.fsum(abs(b[k])*R**k for k in range(nn))
    xs=[mp.mpf(k)/40 for k in range(1,41)]; v_=mp.fsum(R**m*(1+m)**hf*max(abs(mp.fsum(i*c[m][i]*q**i for i in range(KT)))*q**(2*m) for q in xs) for m in range(nn))
    worst=[max(u,w) for u,w in zip(worst,(e_/C['LE'],b_/C['Lb'],v_/C['v']))]
# Lemma 10.1 (ii) on P_0, first two coefficients of tau*m^: tau^1 m(x) + tau^0 mm(x), n=60. Value: excess of sup_x|.|_0 over the bound R_(sigma_n). Control: excess of the sum of the suprema
gs_=mp.fsum(i*(i-1)*Gs[i]*prs**i+4*i*Gs[i]*prs**i+2*Gs[i]*prs**i for prs in[mp.mpf(prof.rs.mid().str(50,radius=False))] for i in range(KT)); rs0=mp.mpf(prof.rs.mid().str(50,radius=False)); gam=-gs_*rs0**2/Mst
def mm(x):
    g_=mp.fsum(c*x**i for i,c in enumerate(Gs)); xm=mp.fsum((i+2)*c*x**(i+2) for i,c in enumerate(Gs))/Mst; et=mp.log(x/mp.mpf('.005'))/mp.log(rs0/mp.mpf('.005')) if x<rs0 else mp.log(x)/mp.log(rs0)
    return x*x*g_/Mst,2/rs0*x*x*g_/Mst+et*2/(gam*rs0)*xm-2*x*g_/Mst
R0_=mp.mpf(P['R0']); dn=mp.mpf(2)**-62; pts=[mm(rs0+(mp.mpf(k)/400-rs0)*q) for k in(2,400) for q in[mp.mpf(i)/200 for i in range(201)]]+[mm(rs0+s_*mp.mpf(10)**-k) for k in range(3,12) for s_ in(-1,1)]
rec('T8 Lemma 10.1 (ii), n=60',max(0,max((R0_/2-dn*R0_/2)*a_+abs(b_) for a_,b_ in pts)-R0_/2),1e-9,(R0_/2-dn*R0_/2)*max(a_ for a_,b_ in pts)+max(abs(b_) for a_,b_ in pts)-R0_/2)
for nme,w_ in zip(('||E||','||beta||','V_chi'),worst):
    bad+=not w_<=1; print('T7 size/bound, %-19s value %8.1e (must be <=1; no control)'%(nme,float(w_)),'ok' if w_<=1 else 'FAILED')
print('FAILED: %d'%bad if bad else 'all checks passed')
