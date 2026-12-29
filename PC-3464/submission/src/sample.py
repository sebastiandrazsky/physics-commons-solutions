# Sanity check of the theorems at random rational points (exact Fractions); m = 0, generic m, both extremal branches A, B, and branch C. Not a step of the proof.
from exact import *
from types import SimpleNamespace as NS
from fractions import Fraction as Fr
rng=random.Random(int(os.environ.get('SEED','11'))); D=polys(); one=Fr(1); R=lambda a,b,n=97:a+(b-a)*Fr(rng.randrange(1,n),n)
bad=[]; bps=[]; NP=int(os.environ.get('NPAR','8')); mins=[]
nm={(0,1):'Ntp',(0,2):'Nts',(1,1):'Npp',(1,2):'Nps',(2,2):'Nss'}
for it in range(NP):
    rho=R(Fr(0),Fr(1),23); z=rho+1/rho; w=z*z; r=1/rho**2; m=[Fr(0),R(-1/(1+z),1/(1+z),29),1/(1+z),-1/(1+z)][it%4]; b=R(Fr(-1),Fr(1),19); qm=1/((1-m)*(w-4))
    while 1:
        q=R(-3*qm,3*qm,41); par=formulas('par',dict(w=w,m=m,q=q,b=b),one)
        if par['Fp']>0 and par['Fm']>0: break
    par['r']=r; c=par['c']; t=formulas('tau',par,one); pf,ps=par['pph'],par['pps']; n1=(t['tau1'],pf,-ps); n2=(t['tau2'],ps,-pf); de=n1[1]*n2[2]-n1[2]*n2[1]
    dT=(one,(n1[2]*n2[0]-n1[0]*n2[2])/de,(n1[0]*n2[1]-n1[1]*n2[0])/de); q2=lambda x:m*m*x*x-par['T0']*x+1; q1=lambda x:x*x+(w-2)*x+1
    par2=dict(par); ch=formulas('charges',par2,one); bps.append(ch['Mh']>abs(ch['Qh']))
    for _ in range(2):
        u=R(-r,-1/r,61); hi=1/par['T0']; v=R(-1/r,hi,53)                       # 1/T0 <= x2 because q2(1/T0)=m^2/T0^2>=0
        x=(u,v,w,m,q,c,b); X=ev(D['X'],x); P=X/(m-1); W=ev(D['ntt'],x)+(u-v)**2*sum(dT[i]*dT[j]*(1 if i==j else 2)*ev(D[n],x) for (i,j),n in nm.items()); gT=W/(q1(u)*q2(u)*q1(v)*q2(v)*X)
        ok=P>0 and -gT>=(1-b*b)**2; mins.append(float(-gT/(1-b*b)**2)); bad.append(not ok)
check('%d random parameter points, 2 space-time points each: P>0 and -g^TT >= (1-b^2)^2'%NP,not any(bad),'smallest ratio %.6f'%min(mins))
check('the same points: M > |Q|',all(bps))
okC=[]; low=[]
for it in range(12):
    p=R(Fr(0),Fr(7,4),31); s_=(1+p*p)/(2*p)*(1+R(Fr(0),Fr(3),37)); b=R(Fr(-1),Fr(1),19); U=R(Fr(-1),Fr(1),41); V=1+R(Fr(0),Fr(8),43)
    if p*p>=3: continue
    C=table('metric_C.txt',NS(one=one),dict(U=U,V=V,p=p,b=b,s=s_)); m=(1-p*p)/(3+p*p); G0=2*(1-m*m); T=(one,C['al'],C['be']); P=C['X']/(m-1)
    W=C['ntt']+(U-V)**2*sum(T[i]*T[j]*(1 if i==j else 2)*C[n] for (i,j),n in nm.items()); g_=W/((1-m)*G0**2*(U*U-1)*(V*V-1)*P); okC.append(P>0 and g_>=(1-b*b)**2); low.append(float(g_/(1-b*b)**2))
check('branch C, %d random points: P_C>0 and -g^TT >= (1-b^2)^2'%len(okC),len(okC)>=8 and all(okC),'smallest ratio %.6f'%min(low))
finish('sample')
