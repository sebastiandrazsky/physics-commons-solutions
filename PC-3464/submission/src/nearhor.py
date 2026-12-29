# Near-horizon geometry of the branches A, B, C (Section 5.4) from the general formula, against data/nearhorizon_{A,B,C}.txt; area law. Exact.
from exact import *
from math import comb
import sys
BR=sys.argv[1]; D=polys() if BR!='C' else None
nm={(0,1):'Ntp',(0,2):'Nts',(1,1):'Npp',(1,2):'Nps',(2,2):'Nss'}
if BR!='C':
    K=Field(['u','t','b','y']); u,t,b,y=K.gens; one=K.one; o0=0*one
    f=formulas('AB',dict(t=t,y=y),one); w,h,r=f['w'],f['h'],f['r']; m,q=(f['mA'],f['qA']) if BR=='A' else (f['mB'],f['qB'])
    par=formulas('par',dict(w=w,m=m,q=q,b=b),one); par['r']=r; c=par['c']; x1,x3=-1/r,-1*r
    check('T0^2=4m^2, h=T0/(2m^2) is the double root',par['T0']**2==4*m*m and h==par['T0']/(2*m*m)); g2=m*m*(h*h+(w-2)*h+1); gu=(u*u+(w-2)*u+1)*m*m*(u-h)**2
    def tay(n,j): return subst(K,[(t_[0],t_[1]-j)+tuple(t_[2:7])+(t_[7]*comb(t_[1],j),) for t_ in D[n] if t_[1]>=j],u,h,w,m,q,c,b)
    N={}
    for (i,j),n in nm.items(): N[i,j]=N[j,i]=[tay(n,k) for k in range(3)]
    z=[tay('ntt',k) for k in range(3)]; e=1/(u-h); N[0,0]=[z[0]*e**2,(z[1]+2*z[0]*e)*e**2,(z[2]+2*z[1]*e+3*z[0]*e*e)*e**2]
    c1=(1-m)*w*w; pre=c1*gu; Z=1; P=lambda j:tay('X',j)/(m-1); F0=P(0)/(w*w*(u-h)**2); Lam=F0/g2
    # vector p from the closed form of nu: p=d nu/dh + nu/(2h) at fixed w ; derivative computed exactly with a second field variable
    K3=Field(['h','t','b','y']); H,t3,b3,y3=K3.gens; f3=formulas('AB',dict(t=t3,y=y3),K3.one); m3,q3=(f3['mA'],f3['qA']) if BR=='A' else (f3['mB'],f3['qB'])
    p3=formulas('par',dict(w=f3['w'],m=m3,q=q3,b=b3),K3.one); nu3=formulas('nu',dict(p3,h=H),K3.one)
    def back(x): 
        S=lambda Q:subst(K,[(int(e_[0]),int(e_[1]),int(e_[2]),int(e_[3]),0,0,0,int(k)) for e_,k in Q.to_dict().items()] or [(0,)*8],h,t,b,y,o0,o0,o0); return S(x.n)/S(x.d)
    nu=[back(nu3[k]) for k in ('nut','nuf','nup')]; dnu=[back(K3.R(nu3[k].n.derivative(0)*nu3[k].d-nu3[k].n*nu3[k].d.derivative(0),nu3[k].d**2)) for k in ('nut','nuf','nup')]
    pp=[dnu[i]+nu[i]/(2*h) for i in range(3)]
    check('(5.2) N^{mn}(u,h+d) = c1 g(u) h (nu+d p)(nu+d p) + O(d^2)',all(N[i,j][0]==pre*h*nu[i]*nu[j] and N[i,j][1]==pre*h*(nu[i]*pp[j]+nu[j]*pp[i]) for i in range(3) for j in range(3)))
    check('(5.3) nu^phi, nu^psi',nu[1]==(one if BR=='A' else 1+par['al']) and nu[2]==(-1*c if BR=='A' else c*(1+par['al'])))
    n=[x/nu[Z] for x in nu]; pp=[x/nu[Z] for x in pp]; hh=h*nu[Z]**2; an=[(tay('at',j)/(1-b*b),tay('ap',j),tay('as',j)) for j in (0,1)]; X=[tay('X',j) for j in (0,1)]
    M=lambda i,j:-1*(N[i,j][2]-pre*hh*pp[i]*pp[j])/(pre*g2)
    nu2=g2**2/hh; UU=lambda:None
    zc,zd=(1/(x1-h)+1/(x3-h))/2,(1/(x1-h)-1/(x3-h))/2; Uu=(1/(u-h)-zc)/zd; names=dict(U=Uu,t=t,b=b,y=y); rl=formulas('tau',par,one); n1=(rl['tau1'],par['pph'],-par['pps']); n2=(rl['tau2'],par['pps'],-par['pph'])
    lam2=4*r**3/((r*r-1)**2*(1+r)**2*(1-m*m)**2); lam=2*t**3/((r*r-1)*(1+r)*(1-m*m)); check('lam rational in t',lam*lam==lam2)
    G2=g2; norm=1/(1-Uu*Uu)
else:
    K=Field(['U','V','p','b','s']); U,V,p,b,s=K.gens; one=K.one; o0=0*one; ctx=K.ctx; names=dict(U=U,V=V,p=p,b=b,s=s)
    C=table('metric_C.txt',K,names); f=formulas('C',dict(p=p,b=b,s=s),one); m,G0,c=f['m'],f['G0'],f['c']
    def co(x,k): return K.R(ctx.from_dict({(e[0],0)+tuple(e[2:]):a for e,a in x.n.to_dict().items() if e[1]==k}),x.d)
    N={}
    for (i,j),n in nm.items(): N[i,j]=N[j,i]=[co(C[n],4-k) for k in range(3)]
    t=[co(C['ntt'],6-k) for k in range(3)]; N[0,0]=[t[0],t[1]+2*U*t[0],t[2]+2*U*t[1]+3*U*U*t[0]]
    Z=2; pre=16*(1-m)*G0*(U*U-1); hh=N[Z,Z][0]/pre; n=[N[i,Z][0]/N[Z,Z][0] for i in range(3)]; pz=N[Z,Z][1]/N[Z,Z][0]/2; pp=[N[i,Z][1]/N[Z,Z][0]-n[i]*pz for i in range(3)]
    X=[co(C['X'],2-j) for j in (0,1)]; an=[(co(C['at'],2-j)/(1-b*b),co(C['ap'],2-j),co(C['as'],2-j)) for j in (0,1)]
    # (dV^2/(V^2-1)) P_C/(16 G0 V^2) : same shape with g2 -> G0, c1 g(u) -> 16(1-m)G0(U^2-1)
    Lam=X[0]/((m-1)*16*G0); nu2=G0**2/hh; Uu=U; lam=f['lamC']; n1=(C['tau1'],f['pphC'],-f['ppsC']); n2=(C['tau2'],f['ppsC'],-f['pphC'])
    M=lambda i,j:-1*(N[i,j][2]-pre*hh*pp[i]*pp[j])/(pre*G0)
A_,B_=[i for i in range(3) if i!=Z]; T=table('nearhorizon_%s.txt'%BR,K,names)
Kv=[pp[i]-n[i]*pp[Z] for i in range(3)]
def Mc(i,j): return -1*((N[i,j][2]-n[i]*N[Z,j][2]-n[j]*N[i,Z][2]+n[i]*n[j]*N[Z,Z][2])-pre*hh*Kv[i]*Kv[j])/(pre*(G0 if BR=='C' else g2))
check('Lam',Lam==T['Lam']); check('nu2',nu2==T['nu2']); check('K^a',Kv[A_]==T['K1'] and Kv[B_]==T['K2']); check('n^a',n[A_]==T['n1'] and n[B_]==T['n2'])
w1=(1-Uu*Uu)/(G0 if BR=='C' else g2); check('M^{ab} of (5.10) = gamma Mfile^{ab}/(1-U^2)',Mc(A_,A_)==T['M11']/w1 and Mc(A_,B_)==T['M12']/w1 and Mc(B_,B_)==T['M22']/w1)
aa=[an[0][i]/X[0] for i in range(3)]; e1=sum(((an[1][i]*X[0]-an[0][i]*X[1])*n[i] for i in range(3)),o0)/(X[0]*X[0]); E0=e1+Kv[A_]*aa[A_]+Kv[B_]*aa[B_]
check('gauge field a_a, E0 (constant)',aa[A_]==T['a1'] and aa[B_]==T['a2'] and E0==T['E0'] and free(E0,0))
l1=[lam*(n1[i]-n[i]*n1[Z]) for i in range(3)]; l2=[lam*(n2[i]-n[i]*n2[Z]) for i in range(3)]
check('period vectors',l1[A_]==T['m1_1'] and l1[B_]==T['m1_2'] and l2[A_]==T['m2_1'] and l2[B_]==T['m2_2'])
dM=(T['M11']*T['M22']-T['M12']**2); al=T['Lam']**3*(1-Uu*Uu)/dM; check('Lam det(gam)/(1-U^2) independent of U',free(al,0))
# poles: (M11 M12; M12 M22) adj . m1 = 0 at U=+-1 is the statement gam(m1,.)=0 ; gam(m1,m1)/((1-U^2)Lam)=1
ad=(T['M22']*l1[A_]-T['M12']*l1[B_],T['M11']*l1[B_]-T['M12']*l1[A_])
def pole(x,val):
    S=lambda Q:subst(K,[(int(e[0]),)+tuple(int(e[i]) if i<len(e) else 0 for i in range(1,7))+(int(k),) for e,k in Q.to_dict().items()],val,*(K.gens[1:]+[o0]*(7-len(K.gens)))); return S(x.n)/S(x.d)
vals=(one,-1*one) if BR=='C' else (x1,x3)
check('gam(m1,.) = 0 at the poles',all(pole(x,v)==o0 for x in ad for v in vals)); gm=(ad[0]*l1[A_]+ad[1]*l1[B_])/dM   # = gam(m1,m1)/((1-U^2) Lam)
check('no conical singularity: gam(m1,m1)/((1-U^2) Lam) = 1 at the poles',all(pole(gm,v)==one for v in vals))
A2=al*(l1[A_]*l2[B_]-l1[B_]*l2[A_])**2; check('A2 (file) = (A_H/8 pi^2)^2',A2==T['A2'])
de=n1[1]*n2[2]-n1[2]*n2[1]; Tn=n[0]+((n1[2]*n2[0]-n1[0]*n2[2])*n[1]+(n1[0]*n2[1]-n1[1]*n2[0])*n[2])/de                 # T(n)
tb=formulas('nh'+BR,dict(T_=f['T_'],t=t,b=b,y=y) if BR!='C' else dict(p=p,b=b),one)
check('printed closed forms of nu2, Lam det(gam)/(1-U^2), ratio of n',nu2==tb['nu2'+BR] and al==tb['Ld'+BR] and n[3-Z]==tb['nr'+BR])
fa=one if BR=='C' else ((x1-x3)/((h-x1)*(h-x3))/2)**2
check('(4.6) area: (A_H/8 pi^2)^2 = lam^4 (p_psi^2-p_phi^2)^2 h T(n)^2 * (1/4)(int du/(u-h)^2)^2',A2==lam**4*de*de*hh*Tn*Tn*fa)
if BR=='C': F=formulas('Ccharges',f,one); Mq,Qq,Dq=F['MC']*2/3,F['QC']/3,F['DC']; ch=table('charges_C.txt',K,names); j1,j2=8*ch['J_S1'],8*ch['J_S2']
else:
    F=formulas('charges',par,one); Mq,Qq=F['Mh']*2/3,F['Qh']/3; Dq=lam*formulas('axisgauge',par,one)['Dhat']; g=lambda sg:(lambda x:x['Jpre']*x['JJ'])(formulas('JJ',dict(par,q=sg*q,c=sg*c,b=sg*b),one)); a,bb=g(one),g(-1*one); j1,j2=(a+bb)/2/lam,(a-bb)/2/lam
    ch=table('charges_%s.txt'%BR,K,names); check('charges_%s.txt'%BR,ch['M']==Mq and ch['Q']==Qq and ch['D']==Dq and 8*ch['J_S1']==j1 and 8*ch['J_S2']==j2)
Fq=formulas('arealaw',dict(J1=j1,J2=j2,Q3=Qq,D=Dq),one)['Far']; check('(5.12) area law, sign %s'%('-' if BR=='B' else '+'),A2==(-1*Fq if BR=='B' else Fq))
finish('nearhor '+BR)
