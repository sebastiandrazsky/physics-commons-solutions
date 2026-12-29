# Exact identities (rational functions over Q, python-flint) behind Section 1.3 and Appendix A. The formulas are read from proof.md.
from exact import *
import time
D=polys(); IJ={'Npp':(1,1),'Nps':(1,2),'Nss':(2,2),'Ntp':(0,1),'Nts':(0,2)}
check('degrees: X, a_t, a_phi, a_psi <= (2,2) and N^mn <= (4,4) in (u,v), (u-v)^2 N^tt <= (6,6)',
  all(max(t[i] for t in D[n])<=d for i in (0,1) for n,d in (('X',2),('at',2),('ap',2),('as',2),('Npp',4),('Nss',4),('Nps',4),('Ntp',4),('Nts',4),('ntt',6))))
# --- closed forms of X and a_t, c independent of b
K=Field(['u','v','w','m','q','c','b']); u,v,w,m,q,c,b=K.gens; one=K.one
e=formulas('par',dict(w=w,m=m,q=q,b=b),one); e.update(c=c,u=u,v=v); f=formulas('at',formulas('Pc',e,one),one)
poly=lambda n:K.R(K.ctx.from_dict({t[:7]:t[7] for t in D[n]}))
check('(1.6) X = (m-1) P, P in closed form (c free)',poly('X')==(m-1)*f['Pc']); check('(1.7) a_t in closed form (c free)',poly('at')==f['atc'])
check('a_t vanishes on u=v',subst(K,D['at'],u,u,w,m,q,c,b)==0*one)
# --- constants C^mn: coefficient of u^4 v^4
lead=lambda n:K.R(K.ctx.from_dict({(0,0)+t[2:7]:t[7] for t in D[n] if t[0]==4 and t[1]==4}))/((1-m)*w**2*m**4)
d=formulas('dual',dict(formulas('dualcoef',e,one),h=one),one); bi=1/b; d2=formulas('dual',dict(formulas('dualcoef',dict(e,b=bi),one),h=one),one)
check('(A.3) constants C^mn',lead('Npp')==d['Cff'] and lead('Nss')==-d['Cff'] and lead('Nps')==0*one and lead('Ntp')==d['Ctf'] and lead('Nts')==b**3*d2['Ctf'])
# --- lines u=x1,x3 and v=x1,x3
K=Field(['z','r','m','q','b']); z,r,m,q,b=K.gens; one=K.one; w=(r+1)**2/r
par=formulas('par',dict(w=w,m=m,q=q,b=b),one); c=par['c']; pre=(1-m)*w**2
g=lambda x:(x*x+(w-2)*x+1)*(m*m*x*x-par['T0']*x+1)
S=lambda n,a:subst(K,D[n],a[0],a[1],w,m,q,c,b)
t1=formulas('tau',dict(par,r=r),one); t2=formulas('tau',dict(par,r=1/r),one); G=formulas('axisgauge',dict(par,r=r),one); Gi=formulas('axisgauge',dict(par,r=1/r),one)
check('tau1 is the same on u=x1 and u=x3 (r -> 1/r)',t1['tau1']==t2['tau1'])
check('p_psi^2-p_phi^2 = (1-c^2) F+ F-',par['pps']**2-par['pph']**2==(1-c*c)*par['Fp']*par['Fm'])
def line(name,x,side,vec,Phi):
    a=(x,z) if side=='u' else (z,x); f=pre*(-1*x if side=='u' else x)*g(z)
    ok=all(S(n,a)==f*vec[i]*vec[j] for n,(i,j) in IJ.items()) and S('ntt',a)==f*vec[0]**2*(x-z)**2; check('(1.8) rank one, '+name,ok)
    A=S('at',a)*vec[0]/(1-b*b)+S('ap',a)*vec[1]+S('as',a)*vec[2]; check('(1.9) A(vector) constant and equal to the printed value, '+name,A==Phi*S('X',a))
n1=(t1['tau1'],par['pph'],-par['pps'])
line('u=x1',-1/r,'u',n1,G['Ph1']); line('u=x3',-1*r,'u',n1,G['Ph3'])
line('v=x1',-1/r,'v',(t1['tau2'],par['pps'],-par['pph']),G['Ps1']); line('v=x3',-1*r,'v',(t2['tau2'],par['pps'],-par['pph']),Gi['Ps1'])
check('(1.10) dipole: A(n1)|x1 - A(n1)|x3',G['Ph1']-G['Ph3']==G['Dhat'])
co=formulas('corner',dict(par,r=r),one); x1,x3=-1/r,-1*r
check('(1.11) P(x1,x1)',S('X',(x1,x1))==(m-1)*co['P11']); check('(1.12) P(x3,x1)',S('X',(x3,x1))==(m-1)*co['P31'])
# --- lines v=h and u=h, h any root of q2: w = (h-1)(1-m^2 h)/(m^2 h)
K=Field(['z','h','m','q','b']); z,h,m,q,b=K.gens; one=K.one; w=(h-1)*(1-m*m*h)/(m*m*h)
par=formulas('par',dict(w=w,m=m,q=q,b=b),one); c=par['c']; pre=(1-m)*w**2
check('E = (1-m h)^2/h',par['E']==(1-m*h)**2/h)
nu=formulas('nu',dict(par,h=h),one); du=formulas('dual',dict(formulas('dualcoef',par,one),h=h),one); dg=formulas('dualgauge',dict(par,h=h),one)
line('v=h (h a root of q2)',h,'v',(nu['nut'],nu['nuf'],nu['nup']),dg['Ps2']); line('u=h (h a root of q2)',h,'u',(du['nst'],nu['nup'],nu['nuf']),dg['Ph2'])
finish('boundary')
