# Jacobian of (M,J_S1,D,J_S2,Q) with respect to (L,r,m,q,b) at q=b=0 (Section 4.4), exact, from the printed charge formulas
from exact import *
K=Field(['r','m','q','b']); r,m,q,b=K.gens; one=K.one
def allc(e_):
    par=formulas('par',e_,one); par['r']=e_['r']; ch=formulas('charges',par,one); ax=formulas('axisgauge',par,one)
    f=lambda sg:(lambda F:F['Jpre']*F['JJ'])(formulas('JJ',dict(par,q=sg*par['q'],c=sg*par['c'],b=sg*par['b']),one))
    a,bb=f(one),f(-1*one); return dict(M=ch['Mh'],Q=ch['Qh'],J1=(a+bb)/2,J2=(a-bb)/2,D=ax['Dhat'],l2=ch['lam2'])      # M/pi, Q/pi, J lam/pi, D/lam, lam^2
o=allc(dict(r=r,m=m,q=q,b=b,w=(r+1)**2/r))
def dif(x,k):
    n,d=x.n,x.d; return K.R(n.derivative(k)*d-n*d.derivative(k),d*d)
def at0(x):
    z=lambda P:K.ctx.from_dict({e:c for e,c in P.to_dict().items() if e[2]==0 and e[3]==0}); return K.R(z(x.n),z(x.d))
v={k:at0(x) for k,x in o.items()}; dv={k:[at0(dif(x,i)) for i in range(4)] for k,x in o.items()}
z0=0*one; f=formulas('jac',dict(r=r,m=m),one)
check('charges at q=b=0',v['M']==f['M0'] and v['Q']==z0 and v['J2']==z0 and v['J1']==f['J0'] and v['D']==f['D0'] and v['l2']==4*r**3/((r**2-1)**2*(1+r)**2*(1-m**2)**2))
check('parity: d(M,J_S1,D)/d(q,b) = 0 and d(J_S2,Q)/d(r,m) = 0',all(dv[k][i]==z0 for k in('M','J1','D') for i in (2,3)) and all(dv[k][i]==z0 for k in('J2','Q') for i in (0,1)))
ll=[dv['l2'][i]/v['l2']/2 for i in (0,1)]
rows=[[2*v['M'],dv['M'][0],dv['M'][1]],[3*v['J1']]+[dv['J1'][i]-v['J1']*ll[i] for i in (0,1)],[v['D']]+[dv['D'][i]+v['D']*ll[i] for i in (0,1)]]
d3=lambda a,b,c: a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])+a[2]*(b[0]*c[1]-b[1]*c[0])
de=d3(*rows); do=dv['J2'][2]*dv['Q'][3]-dv['J2'][3]*dv['Q'][2]
print('   even block',de); print('   odd block',do)
check('(4.8) even block',de==f['Deven']); check('(4.9) odd block',do==f['Dodd'])
# neutral rings m=q=b=0: J_S1^2/M^3 and A_H^2/M^3 as functions of r; two rings with equal charges and different area (Corollary 1)
K=Field(['r']); r=K.gens[0]; one=K.one; o0=0*one
p0=formulas('par',dict(w=(r+1)**2/r,m=o0,q=o0,b=o0),one); p0['r']=r; f=formulas('fold',p0,one); j=formulas('jac',p0,one); l2=formulas('charges',p0,one)['lam2']
ta=formulas('tau',p0,one); nu=formulas('nu',dict(p0,h=one),one); T=lambda x:x[0]-ta['tau2']*x[1]      # n1=(0,0,-1), n2=(tau2,1,0) here, so T = t - tau2 phi
check('m=q=b=0: n1=(0,0,-1), n2=(tau2,1,0)',ta['tau1']==o0 and p0['pph']==o0 and p0['pps']==one)
hz=formulas('horizon',dict(p0,x1=-1/r,x2=one,x3=-1*r,lam2=l2,Tnu=T((nu['nut'],nu['nuf'],nu['nup']))),one)
check('(4.10) (J_S1/pi)^2/(M/pi)^3 = (32/27) jf',j['J0']**2/(l2*j['M0']**3)==one*32/27*f['jf'])
check('(4.10) (A_H/4 pi^2)^2/(M/pi)^3 = (128/27) af',hz['AH2']/j['M0']**3==one*128/27*f['af'])
for t,ok in identities('fold',f,one): check('(fold) '+t,ok)
finish('jacobian')
