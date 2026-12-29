# The closed form of Appendix A at a random point modulo 2^127-1 against data/polys2.txt (plain Python). SEED selects the point.
from lib import *
import random
rng=random.Random(int(os.environ.get('SEED','3'))); D=polys(); one=Mod(1)
def point():
    while 1:
        r,h,q,b=[rnd(rng) for _ in range(4)]; w=(r+1)**2/r; m=((h-1)/(h*(h-1+w))).sqrt()
        if m is not None: return r,h,q,b,w,m
r,h,q,b,w,m=point(); par=formulas('par',dict(w=w,m=m,q=q,b=b),one); par['r']=r; c=par['c']
u,v=rnd(rng),rnd(rng); V=lambda n,u,v:ev(D[n],(u,v,w,m,q,c,b))
Pf=lambda u,v:formulas('at',formulas('Pc',dict(par,u=u,v=v),one),one)
f=Pf(u,v); check('X closed',V('X',u,v)==(m-1)*f['Pc']); check('a_t closed',V('at',u,v)==f['atc'])
ri=1/r; t1=formulas('tau',par,one); t2=formulas('tau',dict(par,r=ri),one)
tau1,tau2,tau2i=t1['tau1'],t1['tau2'],t2['tau2']; check('tau1 even',t2['tau1']==tau1)
h0=1/(m*m*h); x={0:h0,1:-ri,2:h,3:-r}
nu={i:formulas('nu',dict(par,h=x[i]),one) for i in (0,2)}; du={i:formulas('dual',dict(formulas('dualcoef',par,one),h=x[i]),one) for i in (0,2)}
pph,pps=par['pph'],par['pps']
K={1:(tau1,pph,-pps),3:(tau1,pph,-pps)}; L={1:(tau2,pps,-pph),3:(tau2i,pps,-pph)}
for i in (0,2): L[i]=(nu[i]['nut'],nu[i]['nuf'],nu[i]['nup']); K[i]=(du[i]['nst'],nu[i]['nup'],nu[i]['nuf'])
g=lambda z:(z*z+(w-2)*z+1)*(m*m*z*z-par['T0']*z+1); check('g vanishes at x0,x1,x2,x3',all(g(x[i])==0 for i in x))
def gp(i):
    s=m*m
    for j in x:
        if j!=i: s=s*(x[i]-x[j])
    return s
bi=1/b; dbi=formulas('dual',dict(formulas('dualcoef',dict(par,b=bi),one),h=h),one)   # c kept fixed
Cff,Ctf,Cts=du[0]['Cff'],du[0]['Ctf'],b**3*dbi['Ctf']
C={(0,1):Ctf,(0,2):Cts,(1,1):Cff,(1,2):Mod(0),(2,2):-Cff}
nm={(0,1):'Ntp',(0,2):'Nts',(1,1):'Npp',(1,2):'Nps',(2,2):'Nss'}
N={}
for (i,j),n in nm.items():
    s=C[i,j]
    for a in x: s=s+x[a]/gp(a)*(L[a][i]*L[a][j]/(v-x[a])-K[a][i]*K[a][j]/(u-x[a]))
    N[i,j]=(1-m)*w*w*g(u)*g(v)*s; check(n+' closed',N[i,j]==V(n,u,v))
G=formulas('axisgauge',par,one); Gi=formulas('axisgauge',dict(par,r=ri),one)
dg=formulas('dualgauge',dict(par,h=h),one)
Phi={1:G['Ph1'],3:G['Ph3'],2:dg['Ph2']}; Psi={1:G['Ps1'],3:Gi['Ps1'],2:dg['Ps2']}
nodes={}
for i in (1,2,3):
    for j in (1,2,3):
        f=Pf(x[i],x[j]); X=(m-1)*f['Pc']; a=f['atc']/(1-b*b)
        r1=Phi[i]*X-K[i][0]*a; r2=Psi[j]*X-L[j][0]*a; de=K[i][1]*L[j][2]-K[i][2]*L[j][1]
        nodes[i,j]=((r1*L[j][2]-r2*K[i][2])/de,(K[i][1]*r2-L[j][1]*r1)/de)
def interp(k):
    s=Mod(0)
    for i in (1,2,3):
        for j in (1,2,3):
            t=nodes[i,j][k]
            for a in (1,2,3):
                if a!=i: t=t*(u-x[a])/(x[i]-x[a])
                if a!=j: t=t*(v-x[a])/(x[j]-x[a])
            s=s+t
    return s
check('a_phi closed',interp(0)==V('ap',u,v)); check('a_psi closed',interp(1)==V('as',u,v))
co=formulas('corner',par,one); check('P11',V('X',x[1],x[1])==(m-1)*co['P11']); check('P31',V('X',x[3],x[1])==(m-1)*co['P31'])
check('Dhat',G['Ph1']-G['Ph3']==G['Dhat'])
finish('quick')
