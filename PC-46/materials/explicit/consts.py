# Constants of explicit.md, Sections 4 to 11, as upper bounds in ball arithmetic.   usage: consts.py [j ...]   (default 1/2 and 1)
# consts2.py repeats the computation; check.py compares all numbers. It shares with this file the rows and the bounds for Xi_0 in Section 9. second_constants.py has its own rows and its own bounds for Xi_0.
# The numbers in PAR are free choices. Every condition (C..) is checked. Every printed number is a proven bound.
import sys
from flint import arb, ctx
from fractions import Fraction as Q
import prof
from rows import *
ctx.prec=260
A=lambda x:arb(x)
def up(x): return x.abs_upper() if isinstance(x,arb) else arb(x)
def mx(*a):
    m=arb(0)
    for x in a:
        x=up(x)
        if not x<=m: m=x
    return m
def mn(*a):  # smallest of the lower bounds
    m=None
    for x in a:
        x=x.abs_lower()
        if m is None or x<m: m=x
    return m
def L10(x): return float((up(x).log()/A(10).log()).mid())
def ten(k): return (A(10)**A(k)).mid() if isinstance(k,int) else (A(str(k))*A(10).log()).exp().mid()
PAR=dict(rb='0.005',R0='2e17',r0='1e-18',rA='1e-4',hal='1e4',hb='2e21',hB='3e20',hu='3e21',hX='3e5',hBs='10',hHs='1e10',w5='1e26',e1='1e-13',nu0='1e-50')
def sumG(p,sh): # sum |G_k| (k+sh)^p rho_1^(k+sh)
    r=A("1.1"); return up(sum((abs(prof.g[k])*A(k+sh)**p*r**(k+sh) for k in range(prof.KG)),arb(0))+prof.tail*(prof.KG+sh)**p*r**sh)
def run(j,P_,show=True):     # ALL: every bound and every quotient (left side)/(right side) of a condition
    ok=[]; ALL.clear()
    def chk(n,*prs):      # each pair (l,r): the condition is l<r. The quotients l/r are kept for the comparison with consts2.py
        ok.append((n,all(bool(A(l)<A(r)) for l,r in prs))); ALL.update({'%s.%d'%(n.split()[0],i+1):up(A(l))/A(r).abs_lower() for i,(l,r) in enumerate(prs)})
    J=j if isinstance(j,arb) else A(j.numerator)/j.denominator; lam,t,rs,Ms=prof.lam,prof.t,prof.rs,prof.Ms
    a0=5*J/(2*lam); Lam=a0*Ms/4; R0=A(P_['R0']); r0,rA=A(P_['r0']),A(P_['rA']); r1=A("1.1"); rb=A(P_['rb']); Z=4*rb*rb*R0; l=-rb.log()
    hal,hb,hB,hu,hX,hBs,hHs,w5=[A(P_[k]) for k in('hal','hb','hB','hu','hX','hBs','hHs','w5')]
    CG,CG1,G0=sumG(0,0),sumG(1,0),up(prof.Gd(A(0),0)); i0,j0,cD=A("0.0502"),A("0.0263"),A("0.0907")
    # ---- Section 4: rings, small numbers
    c0=mn(Lam/5,A(1)); chk('(C1) core',(2*(Z+r1)*CG/Ms+(Z+r1)*(r0+c0/4)/(2*Lam),R0/8),(rb,A("0.0065")),(ten(6),Z),(5,l))
    p2=A(2).sqrt(); T5=4*p2*R0*A("1.001"); T3=2*p2*R0*A("1.001"); t5=64*p2/R0*A("1.001"); Y=(A("1.01")*T5+r1)/2
    ep=ten(4)/R0; ew=A("1.02")*t5/rb; eD=A("6.1")*ew/rb; eDb=A("6.3")*t5/rb.sqrt()
    chk('(C2) path',(ep,ten(-6)),(5*ep/rb,ten(-3)),(eD*l,A("0.005")))
    cN=A("1.13")*l+A("1.1"); cV=A("2.32")*l+A("3.5")
    # ---- Section 5: adapted path
    g0=-rs*rs*prof.M2(rs)/Ms; Grs=prof.Gd(rs,0); cA=A("1.02")/(a0*Grs); ck=ten(4)/R0     # kappa_n=ck*delta_n
    chk('(C3) base path',(2*A("1.02")*t5/rs*A("1.02")/g0+45*(500/R0)**2,500/R0),(2*A("1.02")*t5/rs*A("1.02")+4*(500/R0)**2,500/R0),(500/R0+ck/2,ep))
    chk('(C4) contraction',(100*ep+2000/R0+60*cA*rA,A("0.25")),(3,g0))
    chk('(C5) steps',(cA*rA,A("0.01")))
    K1,K2,K3=sumG(2,1)/Ms,sumG(2,2)/Ms,sumG(3,2)/Ms
    e2=A("1.02")*(K3*ep+4*K2*ep+3*t5*K1)+10*r0/(a0*Ms); cln=mx(1/rs**2,((rs/rb).log()/(rs-rb))**2); e3=cln/2*e2
    chk('(C6) eps_3',(e3,A("0.1")))
    CNt=A("1.2")*(sumG(0,2)+sumG(1,2))*4/Ms+3*rA/(a0*Ms); chk('(C7) level on the tube',(ck*(CNt+1),A("0.0625")))
    # ---- Section 7: chi in the core
    def S(b,c,x,p=0):
        s=arb(0);u=arb(1)
        for k in range(120): s+=u*(A(k)**p if p else 1); u=u*x/((b+k)*(c+k))
        return up(s+2*u*A(121)**p)
    P1,P1b,P1p,P0,P0p=S(A(2),A("3.5"),t*r1),S(A(2),A("3.5"),t),S(A(1),A("3.5"),t*r1),S(A(1),A("2.5"),t*r1),S(A(1),A("2.5"),t*r1,1)
    Cc0=r1*(P1/8+P1p/10)+P1b/8*(P0+P0p)/A("0.0861"); Cc=Cc0/(1-12*Cc0/(Z-r1)); chk('(C8) core chi',(12*Cc0,Z/2))
    # ---- Section 7: Gronwall and the mode block
    eX=a0*A("1.01")*CG1*ep+r0; cX=a0*G0+eX
    Cp=rb**A("-1.5")*(2*t/5).exp(); Cm=t.exp(); kA=A("1.01")*l+A("0.1"); kB=A("2.03")*l+A("1.5")
    e01=5*ep*lam**2*kA+A("1.01")*eD*(1+kB); e11=ep*(A("2.7")+5*kB)
    eE=Cp*(e01/4+2*t/5*e11)+Cm*(e01/4+t*e11)
    ec=(A("5.5")*ep*lam**2+A("2.4")*eD)/4+t*12*ep; ecm=ec+2*ep*(A("1.02")+t)
    chk('(C9) Gronwall absorption',(eE,A("0.005")),(ecm,A("0.001")))
    def gron(xV,p,cc): return A("1.05")*(Cp*(xV+A("0.26")*p+ec*cc)+Cm*(A("0.26")*p+ecm*cc))
    def block(X):
        LE=X/(lam*a0*i0*cD); Lb=(1+1/cD)*X/j0
        p1=A("1.8")*Lb+A("3.6")*lam*cX*LE; pc=Lb+2*lam*(a0*CG+r0)*LE
        cc=Cc*(pc+1); v=gron(1,p1+1,cc); ac=A("1.1")*cc+kA*v; bb=A("2.3")*cc+kB*v
        SL=12*lam*ac+A("21.6")*cX*LE+1; SP=12*lam*cc+12*(a0*CG+r0)*LE+1; Sa=SL+SP; ca=A("1.1")*(1+SP)
        ee1=ep*(A("2.7")*v+5*bb)
        ee2=1+5*ep*(lam**2*ac+p1+1)+eDb*(v+bb)+A("1.1")*e3*Lb+2*lam*LE*(A("1.8")*eX+A("1.1")*cX*e3)
        ee2c=A("0.4")*rb**A("2.5")*(pc+1+Lb+2*lam*cX*LE+12*cc/(Z-r1))
        eea=1+5*ep*SL+eDb*(A("3.6")+A("3.2")*cV)*(1+Sa)+12*(A("1.8")*eX+A("1.1")*cX*e3)*LE
        eeac=A("0.4")*rb**A("2.5")*(1+12*(a0*CG+r0+cX)*LE+12*ca/(Z-r1))
        Xn=t/2*(4+4*ee1+ee2+ee2c+8*rb**A("1.5")*ep*cc)+lam/12*(4+eea+eeac+4*rb**A("1.5")*ep*ca)
        return Xn,dict(LE=LE,Lb=Lb,cc=cc,v=v,ac=ac,bb=bb,SL=SL,SP=SP,Sa=Sa,ca=ca,p1=p1,pc=pc,ee1=ee1,ee2=ee2,ee2c=ee2c,eea=eea,eeac=eeac)
    b0=block(A(0))[0]; sl=block(A(1))[0]-b0; chk('(C10) block slope',(sl,A("0.9")))
    if not sl<A("0.9"): return False,None,ok
    X=up(b0/(1-sl)); d=block(X)[1]; LE,Lb,ac,cc,ca=d['LE'],d['Lb'],d['ac'],d['cc'],d['ca']
    if P_.get('want'): return True,{k:float(up(x)) for k,x in d.items()},ok      # used by check.py, test T7
    # ---- Section 8: the other unknowns, Gamma=1.  A source <=Gamma in the core norm and <=Gamma on the path has S<=2 in Lemma 4.5
    X0=(a0**2*(144*lam**2/175-16)).sqrt(); uu=Y/(Lam*R0/2)
    chi=mx(ac,cc,d['v'],d['bb'])
    al=A("3.2")*cV*(1+d['Sa'])
    Vbs=A("7.2"); bst=A("6.4")*cV; cbs=A("2.2"); Hs=A("2.05")*(1+T3)*Vbs
    fk=(1+T3)*Vbs+1; kk=A("3.2")*cN*(fk+2); ckk=A("1.1")*(fk+2)
    dBp=A("3.6")*Lam*R0*Lb+lam**2*a0*Y*ac; dBc=Lam*R0*Lb/8+lam**2*a0*Y*cc
    Sv=6*(kk+ckk)+12*(dBp+dBc)+(Vbs+bst+2*cbs)+2*w5
    fv=A("0.51")*Hs+w5; vv=A("3.2")*cV*(fv+Sv); Vv=A("3.6")*(fv+Sv); cvv=A("1.1")*(fv+Sv)
    Gh=A(4)/3*(A("0.5")*(1+T3)*Vbs+A("0.76")*Hs+Vv+w5); Hh=6*Gh
    dta=A("1.01")*Gh+2*fv+2*w5; dX=2*t5*A("1.03")/X0*(2*dta+w5)
    laws=2*(LE+Lb)+4*r0*uu*(ac+cc); Bat=A("1.1")*(dBp+dBc+Y*(ac+cc))+A("0.01")*dta
    at=dict(chi=chi,laws=laws,alpha=al/hal,b=(Hh+bst)/hb,kappa=(Hh+kk+fk)/hb,u=(Hh+vv)/hu,tau=dta/hu,X=dX/hX,Bs=Vbs/hBs,Hs=Hs/hHs,B=Bat/hB)
    Ctot=mx(*at.values())
    # ---- Section 9: majorants. argument = bound for Xi_0 + 2 weights
    q1=J*J; X02=X0*X0; h03=(X02-3*q1)/4; h01=h03/3-(10*q1-A(27)/15-A(117)/25+A(181)/70+A("0.5"))/3; c1=A("1.02")*T5
    y1=(c1+r1)/2; v0=A("1.1")*(2+2*q1+2*q1*c1+12*lam**2*a0**2*y1*CG+A("5.4")+A("23.4")*r1+A("18.1")*r1*r1)
    al0=12*lam*a0*((r1+1)/10+CG/lam**2)+2*J; Va=12*lam*a0*(r1/10+CG1/lam**2)
    b00=abs(h01)+abs(h03)*(r1+2*c1); k00=abs(h01)+3*abs(h03)*c1; u00=2*r1*(abs(h01)+2*abs(h03)*c1)+2*v0; tau0=2*u00
    s0=A("1.1")*Lam*T5; O=MajOps(arb); P=2*Z; e1=A(P_['e1']); chk('(C11) 2Z>2.03/rho_b',(A("2.03")/rb,P))
    Bl=lam**2*a0*s0+1
    chk('(C12) J_1',(e1**3*8*(Bl+2*hB),A("0.01")),(e1**2*4*(Bl+2*hB),A("0.05")),(e1**3*(tau0+2*hu),A("0.01")))
    val={'chi':a0*CG,'al':al0,'b':b00,'u':u00}; dv={'chi':a0*CG1,'al':Va,'b':b00,'u':u00}; hh={'chi':A(1),'al':hal,'b':hb,'u':hu}
    a={'e':M(e1),'rho':M(r1),'y':M(Y),'tau':M(tau0+2*hu),'kap':M(k00+2*hb),'L1':M(lam+2),'Lp':M(lam+2),'I2':M(lam+2),'B':M(Bl+2*hB),'Bp':M(lam**2*a0+2),'J1':M(A("1.2")*Bl+2*hB)}
    for f in val: a[f]=M(val[f]+2*hh[f])
    D_=lambda f:dv[f]+2*hh[f]
    a['gr']=lambda f,h:M(2*P*D_(f)*D_(h)); a['fl']=lambda f:M(2*P*D_(f)); a['rd']=lambda f:M(2*D_(f))
    h=abs(h01)+3*abs(h03)*c1+2*hb
    s={'e':M(e1),'T':M(T5),'Ti':M(t5),'iw':M(A("1.01")*t5),'y':M(Y),'u':M(u00+2*hu),'al':M(al0+2*hal),'kap':M(k00+2*hb),'X':M(X0+2*hX),'tau':M(tau0+2*hu),'Bs':M(2*hBs)}
    for k in('H1','H2','dh','dhb'): s[k]=M(h)
    for k in('Hs','Hs2'): s[k]=M(2*hHs)
    try:
        KIv=[up(G.v/e1**(k+1)) for G,k in zip(interior(O,a),KI)]; KSv=[up(G.v/e1**(k+1)) for G,k in zip(surface(O,s,J),KS)]; Kp=up(pressure(O,a).v/e1**2)
    except AssertionError: ok.append(('(C13) majorants finite',False)); return False,None,ok
    ok.append(('(C13) majorants finite',True))
    W=[1,1,1,1,w5]; WS=[1,1,w5,w5,1,w5]; K=mx(*[k/w for k,w in zip(KIv,W)],*[k/w for k,w in zip(KSv,WS)])
    sX=a0*CG+1; csl=[3*lam+2*sX+2*(lam+1)*sX*uu+uu,12*(1+sX*uu),12*Y/w5]; cs=mx(*csl)
    # ---- Section 10: tube, weight 0, all known quantities <=G=1 times their Section 7, 8 bounds
    pt=Lb+2*lam*cX*LE+1; vt=gron(1,pt,cc); at0=A("1.1")*cc+kA*vt; bt0=A("2.3")*cc+kB*vt; CL=lam**2*at0+pt
    fld=lambda core,f,S:cV*(2*core+f+S)                         # Lemma 4.2 with known core and known boundary values
    alt=fld(ca,1,12*lam*at0+12*cX*LE+1); bst_t=fld(cbs,0,1); kt=fld(ckk,fk,1); dBt=Lam*R0*Lb+(lam**2*a0+1)*Y*at0
    v_t=fld(cvv,fv,6*kt+12*dBt+2*bst_t+w5); lawt=2*(LE+Lb)+4*r0*uu*at0; Bt=A("1.1")*dBt+A("0.01")*dta
    tb=dict(chi=mx(at0,bt0,vt),laws=lawt,alpha=alt/hal,b=(Hh+bst_t)/hb,kappa=(Hh+kt)/hb,u=(Hh+v_t)/hu,B=Bt/hB)
    CM=A(P_.get('fCM',1))*mx(Ctot,*tb.values()); CS=A(P_.get('fCS',1))*204*(8*CM+CL/10)
    dB=(3*Lam*R0+lam**2*a0*Y)*(r0+c0/4); chk('(C14) atoms B, J_1',(dB,hB),(A("1.1")*dB+A("0.01")*hu*(r0+c0/4),hB))
    BBl=[(sX+1)*(lam+2)**2+lam**2*a0+4,12*(sX+1)*(lam+2)+1,12*(Bl+2*hB)/w5+1,Y*(X0+2*hX)**2/w5+1]; BB=mx(*BBl)
    b1=mn(rA*ck/4,r0)/(CS*A(2)**9); b2=c0**2/(BB*CS**2*A(2)**30); b3=c0/(CS*A(2)**10); b=mn(b1,b2,b3)
    raw=L10(mn(b/X0,(b/(2*K)).sqrt())); nu0=A(P_['nu0']); e0=nu0**2
    P0a=2*(abs(h01)+12*abs(h03)+r0*hb+4*r0*hHs)+3; eps=e0*K+r0*cs+nu0*hX
    chk('(C15) C_M eps<1/2',(CM*eps,A("0.5")))
    chk('(C16) smallness of nu_0',(e0,e1),(r0*hX,X0/100),(e0*K,b/2),(nu0*X0,b),(c0/4+r0,1),(e0*K,1),(P0a,ten(4)))
    Ql=[a0*CG+2,lam+2,al0+2*hal,b00+2*hb,k00+2*hb,u00+2*hu,tau0+2*hu,Bl+2*hB,X0+2*hX,2*hHs,h]; Qb=mx(*Ql)
    chk('(C17) final step',(e0*Qb**2,ten(-40)),(4*e0*Kp,A("0.01")))
    ALL.update(CG=CG,CG1=CG1,T5=T5,T3=T3,t5=t5,Y=Y,eD=eD,eB=eDb,cN=cN,cV=cV,cA=cA,K1=K1,K2=K2,K3=K3,eps2=e2,eps3=e3,CN=CNt,Cc=Cc,eX=eX,cX=cX,Cp=Cp,Cm=Cm,kA=kA,kB=kB,ec=ec,ecm=ecm,x0=b0,slope=sl,X=X,
        E=LE,B=Lb,cc=cc,v=d['v'],a=ac,b=d['bb'],SL=d['SL'],SP=d['SP'],ca=ca,p1=d['p1'],pc=d['pc'],ee1=d['ee1'],ee2=d['ee2'],ee2c=d['ee2c'],eea=d['eea'],eeac=d['eeac'],al=al,bst=bst,Hs=Hs,fk=fk,kk=kk,ckk=ckk,dBp=dBp,dBc=dBc,
        Sv=Sv,fv=fv,vv=vv,Vv=Vv,cvv=cvv,G=Gh,d=dta,dX=dX,laws=laws,Bat=Bat,Ctot=Ctot,h1=abs(h01),h3=abs(h03),v0=v0,b00=b00,k00=k00,u00=u00,al0=al0,Va=Va,Bl=Bl,K=K,Kp=Kp,cs=cs,pt=pt,vt=vt,at=at0,bt=bt0,CL=CL,alt=alt,bst_t=bst_t,
        kt=kt,dBt=dBt,v_t=v_t,lawt=lawt,Bt=Bt,CM=CM,CS=CS,BB=BB,b_ast=b,P0a=P0a,Q=Qb,b1=b1,b2=b2,b3=b3,**{n+str(i+1):x for n,l in dict(row=KIv+KSv,cs_=csl,BB_=BBl,Q_=Ql).items() for i,x in enumerate(l)})
    LAST.clear(); LAST.update({'b_0':up(sl),'X_cal':up(X),'E':up(LE),'beta':up(Lb)}); LAST.update({n:L10(x) for n,x in dict(c_chi=cc,v=d['v'],a=ac,b=d['bb'],C_tot=Ctot,C_M=CM,K=K,C_S=CS,frakB=BB,K_p=Kp,Q=Qb,eps_CM=CM*eps).items()}); LAST.update({'-b_*':-L10(b),'-c_0':-L10(c0)})
    if show:
        S_=lambda x:"%.2f"%L10(x)
        print("j",j,"parameters (log10, rho_b plain):",P_)
        print("slope",sl.str(5,radius=False),"| X_cal",X.str(5,radius=False),"| ||E||_1<=",LE.str(5,radius=False),"| ||beta||_0<=",Lb.str(5,radius=False),"| C_c",Cc.str(5,radius=False),"| eps_3",e3.str(3,radius=False))
        print("log10: C_tot",S_(Ctot),"| C_M",S_(CM),"| K",S_(K),"| c_s",S_(cs),"| C_L",S_(CL),"| C_S",S_(CS),"| B",S_(BB),"| c_0",S_(c0),"| b_*",S_(b),'(',S_(b1),S_(b2),S_(b3),')',"| K_p",S_(Kp),"| Q",S_(Qb))
        print("chi: c_chi",S_(cc),"v",S_(d['v']),"a",S_(ac),"b",S_(d['bb']),"| alpha: S_L+S_P",S_(d['Sa']))
        print("path, atoms/weights:",{k:S_(x) for k,x in at.items()}); print("tube, atoms/weights:",{k:S_(x) for k,x in tb.items()})
        print("K interior",[S_(x) for x in KIv],"surface",[S_(x) for x in KSv])
        print("conditions:",' '.join(n.split()[0]+('ok' if c else 'FAILS') for n,c in ok))
        print("nu_0 = 10^%.1f"%L10(nu0),"  e_* = 10^%.1f"%L10(e0)," largest admissible e_*: 10^%.2f"%(2*raw),"  ALL CONDITIONS HOLD:",all(c for _,c in ok))
    return all(c for _,c in ok),2*raw,ok
ALL={}     # all intermediate bounds of the last run, compared with consts2.py by check.py
LAST={}; WORST={}   # key values of the last run; their maxima over a cover
def cover(a,b,N,P_=PAR): # the whole interval a<=j<=b, by N balls
    r=[]; WORST.clear()
    for i in range(N):
        r.append(run((A(a)+(A(b)-A(a))*i/N).union(A(a)+(A(b)-A(a))*(i+1)/N),P_,False))
        for k,x in LAST.items(): WORST[k]=max(WORST.get(k,-1e99),float(x))
    return all(x[0] for x in r),min(-999 if x[1] is None else x[1] for x in r)
if __name__=="__main__":
    for j in([Q(x) for x in sys.argv[1:]] or [Q(1,2),Q(1)]): run(j,PAR); print()
    print("all j in [1/2,1], 32 balls: conditions hold, largest admissible log10 e_*:",cover("0.5","1",32))

    print("maxima over the 32 balls (first four plain, others log10):",{k:"%.6g"%v if k in('b_0','X_cal','E','beta') else "%.3f"%v for k,v in WORST.items()})
