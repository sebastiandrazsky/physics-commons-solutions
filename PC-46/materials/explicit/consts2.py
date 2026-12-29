# Repeated computation of the constants of explicit.md, with separate code for the profile, the majorants and the formulas of Sections 4 to 8 and 10. Ball arithmetic.   usage: consts2.py
# Shared with consts.py, hence not tested by the comparison: the rows (rows.py) and the formulas that bound the atoms of Xi_0 in Section 9. second_constants.py does without both.
# Bessel zero and Phi_b by the library functions bessel_j and 0F1. The majorants are computed in two ways.
# check.py compares every number of the dictionaries V (intermediate bounds) and C (left side / right side of the conditions) with consts.py.
from flint import arb,acb,ctx,arb_series
from fractions import Fraction as Q
import rows
ctx.prec=300; ctx.cap=16
A=lambda x:arb(x)
U=lambda x:A(x).abs_upper() if not isinstance(x,arb) else x.abs_upper()
half=A(1)/2
def Phi(b,x): return (-x).hypgeom_0f1(b)
# ---- profile
def j2(x): return x.bessel_j(A(5)/2)
lo,hi=A("5.7"),A("5.8")
for _ in range(230):
    m=((lo+hi)/2).mid(); s=j2(m)
    if s>0: lo=m
    elif s<0: hi=m
    else: break
lam=lo.union(hi); t=lam**2/4; P52=Phi(A(5)/2,t)
KG=90
def coef(k):
    r=A(1)
    for i in range(k): r=r*t/((i+1)*(A(5)/2+i))
    return -r*(-1)**k/P52
g=[coef(k) for k in range(KG)]; g[0]=g[0]+1
r1=A("1.1")
def SG(p,sh,r=r1): # sum |G_k|(k+sh)^p r^(k+sh)
    return U(sum((abs(g[k])*A(k+sh)**p*r**(k+sh) for k in range(KG)),A(0)))+A(10)**(-60)
def G(x,d=0):
    s=0
    for k in range(KG-1,d-1,-1):
        f=1
        for i in range(d): f*=k-i
        s=s*x+g[k]*f
    return s
Mf=lambda x:x*x*G(x); M1=lambda x:2*x*G(x)+x*x*G(x,1); M2=lambda x:2*G(x)+4*x*G(x,1)+x*x*G(x,2)
lo,hi=A("0.4"),A("0.46")
for _ in range(230):
    m=((lo+hi)/2).mid(); s=M1(m)
    if s>0: lo=m
    elif s<0: hi=m
    else: break
rs=lo.union(hi); Ms=Mf(rs); gam=-rs**2*M2(rs)/Ms
class Maj:   # majorant calculus on power series in e (arb_series). every coefficient nonnegative
    def __init__(s,x): s.v=x
    @staticmethod
    def o(x): return x.v if isinstance(x,Maj) else arb_series([abs(A(x))])
    def __add__(s,x): return Maj(s.v+Maj.o(x))
    __radd__=__sub__=__rsub__=__add__
    def __mul__(s,x): return Maj(s.v*Maj.o(x))
    __rmul__=__mul__
    def __neg__(s): return s
    def __pow__(s,k):
        r=Maj(arb_series([1]))
        for _ in range(k): r=r*s
        return r
class OpS:
    def c(s,x):
        x=abs(A(x.numerator)/x.denominator) if isinstance(x,Q) else abs(A(x)); return Maj(arb_series([x]))
    def z(s,x): return x.v-1
    def exp(s,x): return Maj(x.v.exp())
    def inv(s,x): return Maj(1/(1-s.z(x)))
    def sqrt(s,x): return Maj(2-(1-s.z(x)).sqrt())
    def ln(s,x): return Maj(-(1-s.z(x)).log())
class V:     # the same with numbers: an upper bound of the full sum
    def __init__(s,x): s.v=x
    @staticmethod
    def o(x): return x.v if isinstance(x,V) else abs(A(x))
    def __add__(s,x): return V(U(s.v+V.o(x)))
    __radd__=__sub__=__rsub__=__add__
    def __mul__(s,x): return V(U(s.v*V.o(x)))
    __rmul__=__mul__
    def __neg__(s): return s
    def __pow__(s,k):
        r=V(A(1))
        for _ in range(k): r=r*s
        return r
class OpV(OpS):
    def c(s,x): return V(U(abs(A(x.numerator)/x.denominator) if isinstance(x,Q) else abs(A(x))))
    def z(s,x):
        z=x.v-1
        if not z<half: raise ValueError('C13')
        return z
    def exp(s,x): return V(U(x.v.exp()))
    def inv(s,x): return V(U(1/(1-s.z(x))))
    def sqrt(s,x): return V(U(2-(1-s.z(x)).sqrt()))
    def ln(s,x): return V(U(-(1-s.z(x)).log()))
PAR=dict(rb='0.005',R0='2e17',r0='1e-18',rA='1e-4',ha='1e4',hb='2e21',hB='3e20',hu='3e21',hX='3e5',hBs='10',hH='1e10',w5='1e26',e1='1e-13',nu0='1e-50')
ALL={}
def run(J,par=PAR):
    p={k:A(v) for k,v in par.items()}; C={}; R0,rb,r0,rA=p['R0'],p['rb'],p['r0'],p['rA']
    a0=5*J/(2*lam); La=a0*Ms/4; Z=4*rb**2*R0; l=-rb.log(); c0=(La/5).abs_lower(); s2=A(2).sqrt(); ck=ep=A(10)**4/R0
    CG=(SG(0,0)); CG1=SG(1,0)
    core=((Z+r1)/2)*(a0*CG+r0+c0/4)/La                     # ||y|| ||chi|| /Lambda
    top=lambda *L:[U(x) for x in L]
    C['(C1)']=top(core/(R0/8),rb/A("0.0065"),A(10)**6/Z,5/l)
    T5=A("1.001")*4*s2*R0; T3=A("1.001")*2*s2*R0; t5=A("1.001")*64*s2/R0; Y=(A("1.01")*T5+r1)/2
    ew=A("1.02")*t5/rb; eD=A("6.1")*ew/rb; C['(C2)']=top(ep*10**6,5*ep/rb*1000,eD*l/A("0.005"))
    cN=A("1.13")*l+A("1.1"); cV=(A("2.32")*l+A("3.5"))
    cA=A("1.02")/(a0*G(rs)); x=500/R0
    C['(C3)']=top((2*A("1.02")**2*t5/rs/gam+45*x*x)/x,(2*A("1.02")**2*t5/rs+4*x*x)/x,(x+ck/2)/ep)
    C['(C4)']=top((100*ep+2000/R0+60*cA*rA)*4,3/gam); C['(C5)']=[100*cA*rA]
    K1,K2,K3=SG(2,1)/Ms,SG(2,2)/Ms,SG(3,2)/Ms
    e2=A("1.02")*(K3*ep+4*K2*ep+3*t5*K1)+10*r0/(a0*Ms); cl=((rs/rb).log()/(rs-rb))**2
    assert cl>1/rs**2
    e3=cl*e2/2; C['(C6)']=[e3*10]
    CN=A("4.8")/Ms*sum((abs(g[k])*(k+3)*r1**(k+2) for k in range(KG)),A(0))+3*rA/(a0*Ms); C['(C7)']=[ck*(CN+1)*16]
    def hs(b,c,x,wk=False):   # sum x^k/((b)_k (c)_k), optional factor k
        s=A(0);u=A(1)
        for k in range(160): s+=u*(k if wk else 1); u=u*x/((b+k)*(c+k))
        return U(s)+A(10)**(-60)
    q=t*r1; F1,F1p,F0,F0p,F11=hs(A(2),A("3.5"),q),hs(A(1),A("3.5"),q),hs(A(1),A("2.5"),q),hs(A(1),A("2.5"),q,True),hs(A(2),A("3.5"),t)
    C00=r1*(F1/8+F1p/10)+F11/8*(F0+F0p)/A("0.0861"); C['(C8)']=[24*C00/Z]; Cc=C00/(1-12*C00/(Z-r1))
    ex=A("1.01")*a0*CG1*ep+r0; cX=a0*G(A(0))+ex
    Cp=rb**(-3*half)*(2*t/5).exp(); Cm=t.exp(); kA=A("1.01")*l+A("0.1"); kB=A("2.03")*l+A("1.5")
    # coefficient of v from e_0,e_1 in Lemma 7.2
    c_e0=5*ep*lam**2*kA+A("1.01")*eD*(1+kB); c_e1=ep*(A("2.7")+5*kB)
    cv_=Cp*(c_e0/4+2*t/5*c_e1)+Cm*(c_e0/4+t*c_e1)
    ec=(A("5.5")*ep*lam**2+A("2.4")*eD)/4+12*t*ep; ecm=ec+2*(A("1.02")+t)*ep; C['(C9)']=top(cv_/A("0.005"),1000*ecm)
    i0,j0,cD=A("0.0502"),A("0.0263"),A("0.0907")
    vb=lambda P,cc:A("1.05")*(Cp*(1+A("0.26")*P+ec*cc)+Cm*(A("0.26")*P+ecm*cc))
    eB=A("6.3")*t5/rb.sqrt()
    def step(X):
        E=X/(lam*a0*i0*cD); B=(1+1/cD)*X/j0
        pc=B+2*lam*(a0*CG+r0)*E; p1=A("1.8")*B+A("3.6")*lam*cX*E; cc=Cc*(pc+1); v=vb(p1+1,cc); a=A("1.1")*cc+kA*v; b=A("2.3")*cc+kB*v
        SL=12*lam*a+A("21.6")*cX*E+1; SP=12*lam*cc+12*(a0*CG+r0)*E+1; ca=A("1.1")*(1+SP)
        e1_=ep*(A("2.7")*v+5*b)
        e2p=1+5*ep*(lam**2*a+p1+1)+eB*(v+b)+A("1.1")*e3*B+2*lam*E*(A("1.8")*ex+A("1.1")*cX*e3)
        e2c=A("0.4")*rb**(5*half)*(pc+1+B+2*lam*cX*E+12*cc/(Z-r1))
        eap=1+5*ep*SL+eB*(A("3.6")+A("3.2")*cV)*(1+SL+SP)+12*(A("1.8")*ex+A("1.1")*cX*e3)*E
        eac=A("0.4")*rb**(5*half)*(1+12*(a0*CG+r0+cX)*E+12*ca/(Z-r1))
        X2=t/2*(4+4*e1_+e2p+e2c+8*rb**(3*half)*ep*cc)+lam/12*(4+eap+eac+4*rb**(3*half)*ep*ca)
        return X2,(E,B,cc,v,a,b,SL,SP,ca,dict(pc=pc,p1=p1,ee1=e1_,ee2=e2p,ee2c=e2c,eea=eap,eeac=eac))
    x0=step(A(0))[0]; b0=(step(A(1))[0]-x0); C['(C10)']=[b0/A("0.9")]; X=x0/(1-b0); E,B,cc,v,a,b,SL,SP,ca,more=step(X)[1]
    # Section 8
    r87=144*lam**2/175-16; X0=a0*r87.sqrt(); uu=2*Y/(La*R0); w5=p['w5']
    al=A("3.2")*cV*(1+SL+SP); BV=A("7.2"); bs=A("6.4")*cV; hh=A("2.05")*(1+T3)*BV; fk=BV*(1+T3)+1; k=A("3.2")*cN*(fk+2); kc=A("1.1")*(fk+2)
    b1=A("3.6")*La*R0*B+lam**2*a0*Y*a; b2=La*R0*B/8+lam**2*a0*Y*cc; fv=A("0.51")*hh+w5
    Sv=6*(k+kc)+12*(b1+b2)+A("7.2")+bs+A("4.4")+2*w5; v1=A("3.6")*(fv+Sv); vat=A("3.2")*cV*(fv+Sv); vc=A("1.1")*(fv+Sv)
    gg=A(4)/3*(half*(1+T3)*BV+A("0.76")*hh+v1+w5); dd=A("1.01")*gg+2*fv+2*w5; Xp=A("2.06")*t5/X0*(2*dd+w5)
    law=2*(E+B)+4*r0*uu*(a+cc); Bs=A("1.1")*(b1+b2+Y*(a+cc))+A("0.01")*dd
    at=[cc,v,a,b,law,al/p['ha'],(6*gg+bs)/p['hb'],(6*gg+k+fk)/p['hb'],(6*gg+vat)/p['hu'],dd/p['hu'],Xp/p['hX'],BV/p['hBs'],hh/p['hH'],Bs/p['hB']]
    big=lambda L:max([U(x) for x in L],key=lambda y:float(y.log()))
    Ct=big(at)
    # Section 9, bounds of the atoms of Xi_0: the same formulas as in consts.py. ||y||_1=(Z_1+rho_1)/2, Z_1=1.02 T_5
    c1=A("1.02")*T5; y1=(c1+r1)/2; h3=abs((X0**2-3*J**2)/4); h1=abs((X0**2-3*J**2)/12-(10*J**2-A(27)/15-A(117)/25+A(181)/70+half)/3)
    gA=12*lam**2*a0**2*CG; g0_=A("5.4")+A("23.4")*r1+A("18.1")*r1**2; bd=2+2*J**2+2*J**2*c1
    v0=A("1.1")*(bd+gA*y1+g0_)                            # ||y||_1=(Z_1+rho_1)/2
    b00=h1+h3*(r1+2*c1); k00=h1+3*h3*c1; u00=2*r1*(h1+2*h3*c1)+2*v0
    al0=12*lam*a0*((r1+1)/10+CG/lam**2)+2*J; Va=12*lam*a0*(r1/10+CG1/lam**2); ta0=2*u00; Bl=lam**2*a0*A("1.1")*La*T5+1; e1=p['e1']; pp=2*Z
    C['(C11)']=[A("2.03")/rb/pp]
    C['(C12)']=top(*[800*e1**3*(Bl+2*p['hB']),80*e1**2*(Bl+2*p['hB']),100*e1**3*(ta0+2*p['hu'])])
    vl=dict(chi=a0*CG+2,al=al0+2*p['ha'],b=b00+2*p['hb'],u=u00+2*p['hu']); dv=dict(chi=a0*CG1+2,al=Va+2*p['ha'],b=vl['b'],u=vl['u'])
    hS=h1+3*h3*c1+2*p['hb']
    def rowsval(W,O,e):
        ai=dict(e=e,rho=W(r1),y=W(Y),tau=W(ta0+2*p['hu']),kap=W(k00+2*p['hb']),L1=W(lam+2),Lp=W(lam+2),I2=W(lam+2),B=W(Bl+2*p['hB']),Bp=W(lam**2*a0+2),J1=W(A("1.2")*Bl+2*p['hB']))
        for f in vl: ai[f]=W(vl[f])
        ai['gr']=lambda f,h:W(2*pp*dv[f]*dv[h]); ai['fl']=lambda f:W(2*pp*dv[f]); ai['rd']=lambda f:W(2*dv[f])
        as_=dict(e=e,T=W(T5),Ti=W(t5),iw=W(A("1.01")*t5),y=W(Y),u=W(vl['u']),al=W(vl['al']),kap=W(k00+2*p['hb']),X=W(X0+2*p['hX']),tau=W(ta0+2*p['hu']),Bs=W(2*p['hBs']),H1=W(hS),H2=W(hS),dh=W(hS),dhb=W(hS),Hs=W(2*p['hH']),Hs2=W(2*p['hH']))
        return rows.interior(O,ai),rows.surface(O,as_,J),rows.pressure(O,ai)
    wI=[A(1)]*4+[w5]; wS=[A(1),A(1),w5,w5,A(1),w5]
    I,S,Pr=rowsval(lambda x:V(U(x)),OpV(),V(e1)); Kv=[x.v/e1**(k_+1)/w for x,k_,w in zip(I+S,rows.KI+rows.KS,wI+wS)]; K=big(Kv); Kp=Pr.v/e1**2
    # second way: exact power series of the majorant in e; first neglected-order-free value sum_{q>=1} e1^(q-1) c_{k+q}
    I2,S2,P2=rowsval(lambda x:Maj(arb_series([U(x)])),OpS(),Maj(arb_series([0,1])))
    ser=lambda G,k_,q0:sum((G.v[k_+q]*e1**(q-q0) for q in range(q0,ctx.cap-k_-1)),A(0))
    K2v=big([ser(x,k_,1)/w for x,k_,w in zip(I2+S2,rows.KI+rows.KS,wI+wS)])
    ss=a0*CG+1; csl=[3*lam+2*ss+2*(lam+1)*ss*uu+uu,12*(1+ss*uu),12*Y/w5]; cs=big(csl)
    # Section 10
    pt=B+2*lam*cX*E+1; vt=vb(pt,cc); at_=A("1.1")*cc+kA*vt; bt_=A("2.3")*cc+kB*vt; CL=lam**2*at_+pt; qq=lambda c,f,S:cV*(2*c+f+S)
    alt=qq(ca,1,12*lam*at_+12*cX*E+1); bst=qq(A("2.2"),0,1); kt=qq(kc,fk,1); Bt=La*R0*B+(lam**2*a0+1)*Y*at_; vtt=qq(vc,fv,6*kt+12*Bt+2*bst+w5)
    CM=big([Ct,at_,bt_,vt,alt/p['ha'],(6*gg+bst)/p['hb'],(6*gg+kt)/p['hb'],(6*gg+vtt)/p['hu'],2*(E+B)+4*r0*uu*at_,(A("1.1")*Bt+A("0.01")*dd)/p['hB']])
    CS=(204*(8*CM+CL/10))
    dB=(3*La*R0+lam**2*a0*Y)*(r0+c0/4); C['(C14)']=top(dB/p['hB'],(A("1.1")*dB+(r0+c0/4)*p['hu']/100)/p['hB'])
    fBl=[(ss+1)*(lam+2)**2+lam**2*a0+4,12*(ss+1)*(lam+2)+1,12*(Bl+2*p['hB'])/w5+1,Y*(X0+2*p['hX'])**2/w5+1]; fB=big(fBl)
    low=lambda L:min([x.abs_lower() for x in L],key=lambda y:float(y.log())); bl=[low([rA*ck/4/(512*CS),r0/(512*CS)]),c0**2/(A(2)**30*fB*CS**2),c0/(1024*CS)]; bst_=low(bl)
    nu=p['nu0']; e0=nu**2; eps=e0*K+r0*cs+nu*p['hX']
    C['(C15)']=[2*eps*CM]; P0a=3+2*h1+24*h3+2*r0*p['hb']+8*r0*p['hH']
    C['(C16)']=top(e0/e1,100*r0*p['hX']/X0,2*e0*K/bst_,nu*X0/bst_,c0/4+r0,e0*K,P0a/A(10)**4)
    Ql=[vl['chi'],lam+2,vl['al'],vl['b'],k00+2*p['hb'],vl['u'],ta0+2*p['hu'],Bl+2*p['hB'],X0+2*p['hX'],2*p['hH'],hS]; Qb=big(Ql); C['(C17)']=top(e0*Qb**2*A(10)**40,400*e0*Kp)
    ALL.clear(); ALL.update(CG=CG,CG1=CG1,T5=T5,T3=T3,t5=t5,Y=Y,eD=eD,eB=eB,cN=cN,cV=cV,cA=cA,K1=K1,K2=K2,K3=K3,eps2=e2,eps3=e3,CN=CN,Cc=Cc,eX=ex,cX=cX,Cp=Cp,Cm=Cm,kA=kA,kB=kB,ec=ec,ecm=ecm,x0=x0,slope=b0,X=X,
        E=E,B=B,cc=cc,v=v,a=a,b=b,SL=SL,SP=SP,ca=ca,al=al,bst=bs,Hs=hh,fk=fk,kk=k,ckk=kc,dBp=b1,dBc=b2,Sv=Sv,fv=fv,vv=vat,Vv=v1,cvv=vc,G=gg,d=dd,dX=Xp,laws=law,Bat=Bs,Ctot=Ct,h1=h1,h3=h3,v0=v0,b00=b00,k00=k00,u00=u00,
        al0=al0,Va=Va,Bl=Bl,K=K,Kp=Kp,cs=cs,pt=pt,vt=vt,at=at_,bt=bt_,CL=CL,alt=alt,bst_t=bst,kt=kt,dBt=Bt,v_t=vtt,lawt=2*(E+B)+4*r0*uu*at_,Bt=A("1.1")*Bt+A("0.01")*dd,CM=CM,CS=CS,BB=fB,b_ast=bst_,P0a=P0a,Q=Qb,
        **more,b1=bl[0],b2=bl[1],b3=bl[2],**{n+str(i+1):x for n,l in dict(row=[x.v/e1**(k_+1) for x,k_ in zip(I+S,rows.KI+rows.KS)],cs_=csl,BB_=fBl,Q_=Ql).items() for i,x in enumerate(l)},
        **{'%s.%d'%(n,i+1):x for n,l in C.items() for i,x in enumerate(l)})
    L=lambda x:float((U(x).log()/A(10).log()).mid())
    val=dict(b0=float(U(b0)),X=float(U(X)),E=float(U(E)),B=float(U(B)),c_chi=L(cc),v=L(v),a=L(a),b=L(b),Ct=L(Ct),CM=L(CM),K=L(K),K_series=L(K2v),CS=L(CS),fB=L(fB),Kp=L(Kp),Q=L(Qb),mbst=-L(bst_),mc0=-L(c0),eps3=float(U(e3)),raw=min(-2*L(X0/bst_),L(bst_/(2*K))))
    ok={n:all(bool(A(x)<1) for x in l) for n,l in C.items()}
    return val,{n:max(float(U(x)) for x in l) for n,l in C.items()},ok
if __name__=="__main__":
    print("lambda",lam.str(15),"rho_*",rs.str(12),"M_*",Ms.str(12),"gamma_0",gam.str(10),"G(0)",G(A(0)).str(8),"CG",SG(0,0).str(7),"CG'",SG(1,0).str(7))
    print("Lemma 10.1 (iii): e^{1/36}(22.5/e)^{5/2} =",((A("22.5")/A(1).exp())**A("2.5")*(A(1)/36).exp()).str(8))
    W={};R={};good=True;raw=1e9
    N=32
    for i in range(N):
        J=(half+half*i/N).union(half+half*(i+1)/N); v,c,o=run(J); good&=all(o.values()); raw=min(raw,v['raw'])
        for k,x in v.items(): W[k]=max(W.get(k,-1e99),x)
        for k,x in c.items(): R[k]=max(R.get(k,-1e99),x)
    print("maxima, 32 balls:",{k:round(x,3) for k,x in W.items() if k!='raw'}); print("largest admissible log10 e_*:",raw,"all conditions:",good)
    print("left/right side of each condition (must be <1):",{k:'%.2g'%x for k,x in R.items()})
