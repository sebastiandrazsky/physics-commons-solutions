# M, Q, J_S1, J_S2 read off from the polynomials at the corner u=v=x1 (Section 4.1), as rational functions of (r,m,q,b), compared with the printed formulas
# QUICK=1: the same at one random point modulo 2^127-1 (plain Python; used by coverage.py)
from lib import *
D=polys()
if os.environ.get('QUICK'):
    rng=random.Random(int(os.environ.get('SEED','5'))); r,m,q,b=[rnd(rng) for _ in range(4)]; one=Mod(1); subst=lambda K,T,*x:ev(T,x) if T else Mod(0); K=None
else:
    from exact import *
    K=Field(['r','m','q','b']); r,m,q,b=K.gens; one=K.one
w=(r+1)**2/r; o0=0*one
par=formulas('par',dict(w=w,m=m,q=q,b=b),one); par['r']=r; c=par['c']; t=formulas('tau',par,one); P11=formulas('corner',par,one)['P11']
x1,x3=-1/r,-1*r; q2=lambda x:m*m*x*x-par['T0']*x+1; g1=(x1-x3)*q2(x1)
check("g'(x1) = (r-1/r)(1+1/r)(1-m^2)",g1==(r-1/r)*(1+1/r)*(1-m*m))
# Taylor coefficients at u=v=x1 : d_u^i d_v^j /(i! j!)
from math import comb
def tay(n,i,j):
    T=[(e[0]-i,e[1]-j)+tuple(e[2:7])+(e[7]*comb(e[0],i)*comb(e[1],j),) for e in D[n] if e[0]>=i and e[1]>=j]
    return subst(K,T,x1,x1,w,m,q,c,b)
n1=(t['tau1'],par['pph'],-par['pps']); n2=(t['tau2'],par['pps'],-par['pph']); de=n1[1]*n2[2]-n1[2]*n2[1]
# covectors: dT(n1)=dT(n2)=0,dT(d_t)=1 ; e1(n1)=1,e1(n2)=e1(d_t)=0 ; e2 likewise
dT=(one,(n1[2]*n2[0]-n1[0]*n2[2])/de,(n1[0]*n2[1]-n1[1]*n2[0])/de); e1=(o0,n2[2]/de,-n2[1]/de); e2=(o0,-n1[2]/de,n1[1]/de)
pair=lambda a,v:a[0]*v[0]+a[1]*v[1]+a[2]*v[2]
check('dual basis',pair(dT,n1)==o0 and pair(dT,n2)==o0 and pair(e1,n1)==one and pair(e1,n2)==o0 and pair(e2,n2)==one and pair(e2,n1)==o0)
nm={(0,1):'Ntp',(0,2):'Nts',(1,1):'Npp',(1,2):'Nps',(2,2):'Nss'}
# W=(u-v)^2 N^TT ; Taylor coefficients: (u-v)^2 = (du-dv)^2
def W(i,j):
    s=tay('ntt',i,j)
    for (a,bb),n in nm.items():
        f=dT[a]*dT[bb]*(1 if a==bb else 2)
        for (k,l,co) in ((2,0,1),(1,1,-2),(0,2,1)):
            if i>=k and j>=l and i+j>=2: s=s+f*tay(n,i-k,j-l)*co
    return s
check('N^TT vanishes to the stated order at the corner',W(0,0)==o0 and W(1,0)==o0 and W(0,1)==o0 and W(2,0)==o0 and W(0,2)==o0)
# W = q1(u)(v-x1) h , q1(u)=(u-x1)(u-x3): h00=W11/(x1-x3); h10=(W21-h00)/(x1-x3); h01=W12/(x1-x3)
d=x1-x3; h00=W(1,1)/d; h10=(W(2,1)-h00)/d; h01=W(1,2)/d
Px,Pu,Pv=[tay('X',*a)/(m-1) for a in ((0,0),(1,0),(0,1))]
q2p=2*m*m*x1-par['T0']; den=(1-m)*q2(x1)*d*q2(x1)*Px
check('(3.4) -g^TT = (1-b^2)^2 at infinity',h00==(1-b*b)**2*den)
Lu=h10/h00-q2p/q2(x1)-Pu/Px; Lv=h01/h00-1/d-q2p/q2(x1)-Pv/Px             # d ln(-g^TT) at the corner; u=x1-a, v=x1+a'
check('first order term of ln(-g^TT) is proportional to a+a\'',Lu==-1*Lv)
ch=formulas('charges',par,one)
check('lam^2 = 4|x_i|/g\'(x_i)^2, equal at x1 and x3',ch['lam2']==4/r/(g1*g1) and ch['lam2']==4*r/((x3-x1)*q2(x3))**2)
check('(4.1) M',one*3/8*Lv*4*P11/(w**2*g1)==ch['Mh'])
al_=(tay('at',0,1)*(-1)); check('a_t = alpha(u-v)+...',tay('at',1,0)==al_)
check('(4.1) Q, A_T = -(4Q/(3 pi))/R^2',-1*(one*3/4)*al_*4/((1-m)*w**2*g1)==ch['Qh'])
def Jd(e):   # J/pi * lam ;  J = 4 pi P11 K/((1-m) w^4 g1^4),  K = d_u d_v N^{T' phi_i}, T'=T/(1-b^2), dphi_i = e_i/lam
    s=o0
    for (a,bb),n in nm.items():
        f=dT[a]*e[bb]+(dT[bb]*e[a] if a!=bb else 0*one)
        s=s+f*tay(n,1,1)
    return 4*P11*s/(1-b*b)/((1-m)*w**4*g1**4)
J2,J1=Jd(e1),Jd(e2)
def JJ(sg):
    e=dict(par); e['q'],e['c'],e['b']=sg*q,sg*c,sg*b; f=formulas('JJ',e,one); return f['Jpre']*f['JJ']
a,bb=JJ(one),JJ(-1*one)
check('(4.2) J_S1+J_S2 and J_S1-J_S2',J1+J2==a and J1-J2==bb)
finish('charges'+(' (random point)' if K is None else ''))
