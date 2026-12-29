# Branch C (Section 5.3): boundary identities, structure at the degenerate horizon V=oo, charges. Exact, from data/metric_C.txt (tied to the family by limitC.py).
from exact import *
K=Field(['U','V','p','b','s']); U,V,p,b,s=K.gens; one=K.one; o0=0*one; ctx=K.ctx
C=table('metric_C.txt',K,dict(U=U,V=V,p=p,b=b,s=s)); f=formulas('C',dict(p=p,b=b,s=s),one); m,G0,c=f['m'],f['G0'],f['c']; pps,pph=f['ppsC'],f['pphC']
nm={(0,1):'Ntp',(0,2):'Nts',(1,1):'Npp',(1,2):'Nps',(2,2):'Nss'}
def at(x,i,val):                         # substitute an integer for U (i=0) or V (i=1)
    def g(P):
        d={}
        for e,k in P.to_dict().items(): kk=tuple(0 if j==i else e[j] for j in range(5)); d[kk]=d.get(kk,0)+k*val**int(e[i])
        return ctx.from_dict({a:y for a,y in d.items() if y})
    return K.R(g(x.n),g(x.d))
def co(x,i,n):                           # coefficient of U^n / V^n (denominators do not contain U,V)
    assert all(e[0]==0 and e[1]==0 for e in x.d.to_dict()); return K.R(ctx.from_dict({tuple(0 if j==i else e[j] for j in range(5)):k for e,k in x.n.to_dict().items() if e[i]==n}),x.d)
check('degrees',all(max(int(e[i]) for e in C[n].n.to_dict())<=d for i in (0,1) for n,d in (('X',2),('at',2),('ap',2),('as',2),('Npp',4),('Nss',4),('Nps',4),('Ntp',4),('Nts',4),('ntt',6))))
pre=16*(1-m)*G0; P=C['X']/(m-1)
n1=(C['tau1'],pph,-pps); n2=(C['tau2'],pps,-pph)
def line(name,i,val,vec,sg):
    z=V if i==0 else U; fa=pre*(z*z-1)*sg
    check('(5.6) rank one on '+name,all(at(C[n],i,val)==fa*vec[a]*vec[bb] for n,(a,bb) in ((n,k) for k,n in nm.items())) and at(C['ntt'],i,val)==fa*vec[0]**2*(z-val)**2)
    A=(at(C['at'],i,val)*vec[0]/(1-b*b)+at(C['ap'],i,val)*vec[1]+at(C['as'],i,val)*vec[2])/at(C['X'],i,val); check('(5.6) A(vector) constant on '+name,free(A,0) and free(A,1)); return A
a1=line('U=1',0,1,n1,one); a3=line('U=-1',0,-1,n1,one); line('V=1',1,1,n2,-1*one)
F=formulas('Ccharges',f,one); check('dipole',f['lamC']*(a1-a3)==F['DC'])
# ---- decomposition of P_C=X_C/(m-1) used for its sign
L=formulas('lorentzC',dict(f,U=U,V=V,PC=P,vec=Vec,dot=dot),one)
for t_,ok in identities('lorentzC',L,one): check('(5.5) '+t_[:100],ok)
# ---- structure at V=oo : d=1/V, N=V^4 (N0+N1 d+N2 d^2+...)
N={}
for (i,j),n in nm.items(): N[i,j]=N[j,i]=[co(C[n],1,4-k) for k in range(3)]
t=[co(C['ntt'],1,6-k) for k in range(3)]; N[0,0]=[t[0],t[1]+2*U*t[0],t[2]+2*U*t[1]+3*U*U*t[0]]       # 1/(U-V)^2=d^2(1+2Ud+3U^2d^2+...)
C0=N[2,2][0]; n=[N[i,2][0]/C0 for i in range(3)]; check('(5.7) N0 = C0 n n, n independent of U',all(N[i,j][0]==C0*n[i]*n[j] for i in range(3) for j in range(3)) and all(free(x,0) for x in n))
pz=N[2,2][1]/C0/2; pv=[N[i,2][1]/C0-n[i]*pz for i in range(3)]; check('(5.7) N1 = C0 (n p+p n), p independent of U',all(N[i,j][1]==C0*(n[i]*pv[j]+n[j]*pv[i]) for i in range(3) for j in range(3)) and all(free(x,0) for x in pv))
hC=C0/(pre*(U*U-1)); check('(5.7) C0 = 16(1-m)G0 (U^2-1) hC, hC independent of U',free(hC,0)); H=formulas('Chorizon',f,one); check('(5.7) hC as printed',hC==H['hC'])
an=[C['at']/(1-b*b),C['ap'],C['as']]; A0=[co(x,1,2)/co(C['X'],1,2) for x in an]
A1=[(co(x,1,1)*co(C['X'],1,2)-co(x,1,2)*co(C['X'],1,1))/co(C['X'],1,2)**2 for x in an]
e0=sum((A0[i]*n[i] for i in range(3)),o0); e1=sum((A1[i]*n[i]+A0[i]*pv[i] for i in range(3)),o0); check('(5.7) A(n+d p) = const + const d + O(d^2)',free(e0,0) and free(e1,0))
# ---- T
de=n1[1]*n2[2]-n1[2]*n2[1]; dT=(one,(n1[2]*n2[0]-n1[0]*n2[2])/de,(n1[0]*n2[1]-n1[1]*n2[0])/de); check('T as in metric_C.txt',dT[1]==C['al'] and dT[2]==C['be'])
Tn=sum((dT[i]*n[i] for i in range(3)),o0); check('(5.9) T(n) as printed',Tn==H['TnC'])
# ---- charges from the corner U=V=1
from math import comb
def tay(x,i,j):
    d={}
    for e,k in x.n.to_dict().items():
        if e[0]>=i and e[1]>=j: kk=(0,0)+tuple(e[2:]); d[kk]=d.get(kk,0)+k*comb(int(e[0]),i)*comb(int(e[1]),j)
    return K.R(ctx.from_dict({a:y for a,y in d.items() if y}),x.d)
def W(i,j):
    s_=tay(C['ntt'],i,j)
    for (a,bb),k in nm.items():
        fa=dT[a]*dT[bb]*(1 if a==bb else 2)
        for (x,y,cc) in ((2,0,1),(1,1,-2),(0,2,1)):
            if i>=x and j>=y: s_=s_+fa*tay(C[k],i-x,j-y)*cc
    return s_
P11,Pu,Pv=[tay(P,*a) for a in ((0,0),(1,0),(0,1))]
check('P_C(1,1) printed',P11==formulas('Ccorner',f,one)['P11C'])
# (U-V)^2 N^TT = (U^2-1)(V-1) H ; -g^TT = (U-V)^2 N^TT/((1-m) G0^2 (U^2-1)(V^2-1) P)
h00=W(1,1)/2; h10=(W(2,1)-h00)/2; h01=W(1,2)/2
check('(U-V)^2 N^TT starts with (U-1)(V-1)',W(0,0)==o0 and W(1,0)==o0 and W(0,1)==o0 and W(2,0)==o0 and W(0,2)==o0)
check('-g^TT = (1-b^2)^2 at infinity',h00==(1-b*b)**2*(1-m)*G0**2*2*P11)
Lu=h10/h00-Pu/P11; Lv=h01/h00-one/2-Pv/P11; check('ln(-g^TT) depends on a+a\' at first order',Lu==-1*Lv)
check('(5.8) M',one*3/8*Lv*P11/(8*G0)==F['MC'])
al_=-1*tay(C['at'],0,1); check('(5.8) Q',-1*(one*3)*al_/(32*(1-m)*G0)==F['QC'] and tay(C['at'],1,0)==al_)
e1_=(o0,n2[2]/de,-1*n2[1]/de); e2_=(o0,-1*n1[2]/de,n1[1]/de)
def Jd(e):
    s_=o0
    for (a,bb),k in nm.items(): s_=s_+(dT[a]*e[bb]+(dT[bb]*e[a] if a!=bb else o0))*tay(C[k],1,1)
    return P11*s_/(1-b*b)/((1-m)*1024*G0**4)/f['lamC']
J2,J1=Jd(e1_),Jd(e2_); ch=table('charges_C.txt',K,dict(U=U,V=V,p=p,b=b,s=s))
check('charges_C.txt: M, Q, D, J_S1, J_S2',ch['M']*3/2==F['MC'] and ch['Q']*3==F['QC'] and ch['D']==F['DC'] and 8*ch['J_S1']==J1 and 8*ch['J_S2']==J2)
finish('branchC')
