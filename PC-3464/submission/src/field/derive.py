# Builds derived.txt: alpha_t, Ghat_mn, r^m, p~ from the ten polynomials of the solution (exact division over Z).
# Nothing here is trusted by the certificate: certify.cpp re-checks every defining relation.
import time
from flint import fmpz_mpoly_ctx, Ordering
t0=time.time()
import os
ROOT=os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__)))); SRC=os.path.join(ROOT,'data','polys2.txt')
names=['u','v','w','m','q','c','b']
ctx=fmpz_mpoly_ctx.get(names,Ordering.lex)
P={};cur=None
for l in open(SRC):
    t=l.split()
    if len(t)==1: continue
    if t[0][0].isalpha(): cur=P.setdefault(t[0],{}); continue
    cur[tuple(map(int,t[:7]))]=int(t[7])
F={n:ctx.from_dict(P[n]) for n in ('X','Npp','Nss','Nps','Ntp','Nts','at','ap','as','ntt')}
u,v,w,m,q,c,b=ctx.gens()
def ex(a,d,what):
    k,r=divmod(a,d)
    assert r==0,what
    print('%7.1fs exact %-12s %6d terms, degrees %s'%(time.time()-t0,what,len(k),k.degrees()),flush=True)
    return k
g=lambda z:(z*z+(w-2)*z+1)*(m*m*z*z-(1+m*m-m*m*w)*z+1)
G=g(u)*g(v); s=u-v; s2=s*s; X=F['X']
al=ex(F['at']-b*X,1-b*b,'alphat')
a=[al,F['ap'],F['as']]
Npp,Nss,Nps,Ntp,Nts,n=(F[k] for k in ('Npp','Nss','Nps','Ntp','Nts','ntt'))
M=[[None]*3 for _ in range(3)]
M[0][0]=ex(Npp*Nss-Nps*Nps,G,'M_tt')
M[0][1]=ex(Nps*Nts-Ntp*Nss,G,'M_tp')
M[0][2]=ex(Ntp*Nps-Nts*Npp,G,'M_ts')
M[1][1]=ex(n*Nss-s2*Nts*Nts,G,'M_pp')      # g_pp = M_pp/(s^2 X^2)
M[2][2]=ex(n*Npp-s2*Ntp*Ntp,G,'M_ss')
M[1][2]=ex(s2*Ntp*Nts-n*Nps,G,'M_ps')
nm='tps'
out={'alphat':al}
for i in range(3):
    for j in range(i,3):
        aa=a[i]*a[j]
        if i>0: aa=s2*aa
        out['G'+nm[i]+nm[j]]=ex(M[i][j]+aa,X,'G_'+nm[i]+nm[j])
rt=ex(n*a[0]+s2*(Ntp*a[1]+Nts*a[2]),X,'r^t')
rp=ex(Ntp*a[0]+Npp*a[1]+Nps*a[2],X,'r^p')
rs=ex(Nts*a[0]+Nps*a[1]+Nss*a[2],X,'r^s')
pt=ex(a[0]*rt+s2*(a[1]*rp+a[2]*rs),X,'ptilde')
out.update(rt=rt,rp=rp,rs=rs,ptilde=pt)
with open(os.path.join(ROOT,'data','derived.txt'),'w') as f:
    f.write('%d\n'%len(out))
    for k,p in out.items():
        d=p.to_dict(); f.write('%s %d\n'%(k,len(d)))
        for e,co in d.items(): f.write(' '.join(map(str,e))+' %s\n'%co)
print('done %.1fs'%(time.time()-t0))
