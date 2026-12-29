# Exact identities used for P>0 (Section 3.1) and for the start point of the continuity argument (Section 3.4). Formulas and identities are read from proof.md.
from exact import *
K=Field(['rho','m','q','b','c','u','v']); rho,m,q,b,c,u,v=K.gens; one=K.one; z=rho+1/rho
e=formulas('par',dict(w=z*z,m=m,q=q,b=b),one); e.update(c=c,u=u,v=v,rho=rho,z=z,vec=Vec,dot=dot)       # c independent of b
e=formulas('Pc',e,one); e['S_']=e.pop('S'); e=formulas('Wid',formulas('lorentz',e,one),one)
for s in ('lorentz','Wid'):
    for t,ok in identities(s,e,one): check('(%s) %s'%(s,t[:110]),ok)
n3=1-3*m*b*b; cb=-1*b*(3*m-b*b)/n3
check('|c|<1: n3(1-c)=(1-b)(1+(1+3m)b+b^2), n3(1+c)=(1+b)(1-(1+3m)b+b^2)',n3*(1-cb)==(1-b)*(1+(1+3*m)*b+b*b) and n3*(1+cb)==(1+b)*(1-(1+3*m)*b+b*b))
# start point q=b=0
D=polys(('ntt','Ntp','Nts','Npp','Nps','Nss','X'))
K=Field(['r','m','u','v']); r,m,u,v=K.gens; one=K.one; w=(r+1)**2/r; o0=0*one
S={n:subst(K,D[n],u,v,w,m,o0,o0,o0) for n in D}; f=formulas('start',dict(r=r,m=m,w=w,u=u,v=v,T0=1+m*m-m*m*w),one)
nTT=S['ntt']-2*r*(u-v)**2*S['Ntp']+r*r*(u-v)**2*S['Npp']          # T = t - r phi at q=b=0
check('q=b=0: (u-v)^2 N^TT = (1-m) w^2 q1(u) (v-x1) q2(u) h0',nTT==(1-m)*w**2*(u*u+(w-2)*u+1)*(v+1/r)*(m*m*u*u-f['T0']*u+1)*f['h0'])
check('q=b=0: P = -w^2 u',S['X']==(m-1)*(-1*w**2*u))
for t,ok in identities('start',f,one): check('(start) '+t,ok)
K=Field(['rho','a']); rho,a=K.gens; f=formulas('bps',dict(rho=rho,a=a),K.one)
for t,ok in identities('bps',f,K.one): check('(4.4) '+t,ok)
finish('positivity')
