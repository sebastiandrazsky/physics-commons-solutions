# Branch C: (a) p=1,b=0 is the extremal Pomeransky-Sen'kov ring lambda=2 sqrt(nu); (b) the limit b=sb(1-eta/s), s->oo is the supersymmetric ring of Elvang-Emparan-Mateos-Reall (Section 6.4)
from exact import *
import itertools
# ---------------------------------------------------------------- (a) variables x,y,mu=sqrt(nu)
K=Field(['x','y','mu']); x,y,mu=K.gens; one=K.one; z0=0*one; nu=mu*mu; lam=2*mu; sn=mu; sq=1-nu; s0=(1+nu)/(2*mu); k=(1-nu)/(4*mu)
G=lambda s:(1-s*s)*(1+lam*s+nu*s*s)
H=lambda x,y:1+lam*lam-nu*nu+2*lam*nu*(1-x*x)*y+2*x*lam*(1-y*y*nu*nu)+x*x*y*y*nu*(1-lam*lam-nu*nu)
J=2*k*k*(1-x*x)*(1-y*y)*lam*sn/((x-y)*(1-nu)*(1-nu))*(1+lam*lam-nu*nu+2*(x+y)*lam*nu-x*y*nu*(1-lam*lam-nu*nu))
def F(x,y): return 2*k*k/((x-y)*(x-y)*(1-nu)*(1-nu))*(G(x)*(1-y*y)*(((1-nu)*(1-nu)-lam*lam)*(1+nu)+y*lam*(1-lam*lam+2*nu-3*nu*nu))+G(y)*(2*lam*lam+x*lam*((1-nu)*(1-nu)+lam*lam)+x*x*((1-nu)*(1-nu)-lam*lam)*(1+nu)+x*x*x*lam*(1-lam*lam-3*nu*nu+2*nu*nu*nu)-x*x*x*x*(1-nu)*nu*(-1+lam*lam+nu*nu)))
Oms=-2*k*lam*sq/H(y,x); Opsi=Oms*(1-x*x)*y*sn; Ophi=Oms*(1+y)/(1-lam+nu)*(1+lam-nu+x*x*y*nu*(1-lam-nu)+2*nu*x*(1-y))
h=-1*H(y,x)/H(x,y); g=[[h,h*Opsi,h*Ophi],[h*Opsi,h*Opsi*Opsi+F(y,x)/H(y,x),h*Opsi*Ophi-J/H(y,x)],[h*Ophi,h*Opsi*Ophi-J/H(y,x),h*Ophi*Ophi-F(x,y)/H(y,x)]]
conf=2*k*k*H(x,y)/((x-y)*(x-y)*(1-nu)*(1-nu)); Um=-1*(x+mu)/(1+mu*x); Vm=-1*(y+mu)/(1+mu*y)
C=table('metric_C.txt',K,dict(U=Um,V=Vm,p=one,b=z0,s=s0)); d2=(Um-Vm)*(Um-Vm); G0=2
check('(a) gauge field zero',all(C[n]==z0 for n in ('at','ap','as')))
dU=-1*(1-nu)/((1+mu*x)*(1+mu*x)); check("(a) conformal factor, k=L'(1-nu)/(4 sqrt nu)",(-1*C['X']/(16*-1*d2*G0*(Um*Um-1)))*dU*dU==conf/G(x))
l_=one/2; pps,pph=s0,one; De=pps*pps-pph*pph; al,be=C['al'],C['be']; check('(a) T(n1)=T(n2)=0',C['tau1']+al*pph-be*pps==z0 and C['tau2']+al*pps-be*pph==z0)
cov=[(one,al,be),(z0,-1*pph/(l_*De),-1*pps/(l_*De)),(z0,pps/(l_*De),pph/(l_*De))]
N=[[C['ntt']/d2,C['Ntp'],C['Nts']],[C['Ntp'],C['Npp'],C['Nps']],[C['Nts'],C['Nps'],C['Nss']]]; pre=d2/(G0*G0*(Um*Um-1)*(Vm*Vm-1)*C['X'])
gi=[[sum((cov[A][i]*cov[B][j]*N[i][j] for i in range(3) for j in range(3)),z0)*pre for B in range(3)] for A in range(3)]
def orient(e):
    s=(1,)+e; return all((sum((g[i][q]*gi[q][j]*(s[q]*s[i]) for q in range(3)),z0))==(one if i==j else z0) for i in range(3) for j in range(3))
check('(a) Killing block, all components, with one angle reversed',[orient(e) for e in itertools.product((1,-1),(1,-1))]==[False,True,False,False])
# ---------------------------------------------------------------- (b) variables U,V,p,eta ; S=1/s -> 0
K=Field(['U','V','p','eta','S']); U,V,p,eta,S=K.gens; one=K.one; z0=0*one
def lim(x):
    """value at S=0"""
    def cut(P,n): return K.ctx.from_dict({tuple(e[:4])+(0,):c for e,c in P.to_dict().items() if e[4]==n})
    if x.n==0: return z0
    a=min(int(e[4]) for e in x.n.to_dict()); b=min(int(e[4]) for e in x.d.to_dict()); assert a>=b,'diverges'; return z0 if a>b else K.R(cut(x.n,a),cut(x.d,b))
const=lambda x:free(x,0) and free(x,1)
P2=p**2; q=-1*(P2+3)/(P2+1); cQ=(3*eta*(P2+1)+2*P2)/(2*P2)*q*q; R2=3*(P2+1)/(4*P2)*eta*eta*q*q        # q=-D, calQ, R^2 for L'=1
check('(b) 4 q^2 R^2/(calQ-q^2)^2 = 4p^2/(3(p^2+1))',4*q*q*R2/(cQ-q*q)**2==4*P2/(3*(P2+1)))
x,y=-1*U,-1*V; fi=1+(cQ-q*q)/(2*R2)*(x-y)-q*q/(4*R2)*(x*x-y*y); br=3*cQ-q*q*(3+x+y); wp=-1*q/(8*R2)*(1-x*x)*br; ws=q*3/2*(1+y)+q/(8*R2)*(1-y*y)*br; f=1/fi; hp=(x-y)*(x-y)/(R2*(1-x*x)); hs=(x-y)*(x-y)/(R2*(y*y-1))
E={(0,0):-1*fi*fi+f*(wp*wp*hp+ws*ws*hs),(0,1):-1*f*wp*hp,(0,2):-1*f*ws*hs,(1,1):f*hp,(1,2):z0,(2,2):f*hs}
for sb in (1,-1):
    b=sb*(1-eta*S); s=1/S; C=table('metric_C.txt',K,dict(U=U,V=V,p=p,b=b,s=s)); fc=formulas('C',dict(p=p,b=b,s=s),one); m,G0,lamC,pps,pph=fc['m'],fc['G0'],fc['lamC'],fc['ppsC'],fc['pphC']; De=pps*pps-pph*pph; t='(b) b->%+d: '%sb
    check(t+'conformal factor',lim(C['X']/((m-1)*16*G0))==fi*R2)
    o=1/(1-b*b); cov=[(o,o*C['al'],o*C['be']),(z0,-1*pph/(lamC*De),-1*pps/(lamC*De)),(z0,pps/(lamC*De),pph/(lamC*De))]
    N=[[C['ntt'],C['Ntp']*(U-V)**2,C['Nts']*(U-V)**2],[C['Ntp']*(U-V)**2,C['Npp']*(U-V)**2,C['Nps']*(U-V)**2],[C['Nts']*(U-V)**2,C['Nps']*(U-V)**2,C['Nss']*(U-V)**2]]; pre=1/(G0*G0*(U*U-1)*(V*V-1)*C['X'])
    gi={k:lim(sum((cov[k[0]][i]*cov[k[1]][j]*N[i][j] for i in range(3) for j in range(3)),z0)*pre) for k in E}
    sg=(1,1,-1) if sb==1 else (1,-1,-1); check(t+'inverse metric in (T/(1-b^2),phi1,phi2), six components, orientation signs %s'%(sg,),all(gi[k]==sg[k[0]]*sg[k[1]]*E[k] for k in E))
    an=[C['at']*o,C['ap'],C['as']]; r1=lamC*(C['tau1']*an[0]+pph*an[1]-pps*an[2])/C['X']; r2=lamC*(C['tau2']*an[0]+pps*an[1]-pph*an[2])/C['X']
    at=lambda z,i:(lambda g:K.R(g(z.n),g(z.d)))(lambda Q:(lambda d:K.ctx.from_dict({a:c for a,c in d.items() if c}))((lambda d:[d.__setitem__(tuple(0 if j==i else e[j] for j in range(5)),d.get(tuple(0 if j==i else e[j] for j in range(5)),0)+c) for e,c in Q.to_dict().items()] and d)({})))
    A1,A2=lim(r1-at(r1,0)),lim(r2-at(r2,1)); B1,B2=f*wp-q/2*(1+x),f*ws-q/2*(1+y)
    AT=lim((1-b*b)*C['at']/((1-b*b)*C['X'])); check(t+'gauge field A = +-f dt etc. up to constants',(const(AT-f) or const(AT+f)) and (const(A1-B1) or const(A1+B1)) and (const(A2-B2) or const(A2+B2)))
    F=formulas('Ccharges',fc,one); D_,Q_,M_=lim(F['DC']),lim(F['QC']),lim(F['MC']); check(t+'M=|Q| (sqrt3/2 normalisation), D^2=q^2, 4|Q|/(3 D^2) = calQ/q^2',M_==-1*sb*Q_ and D_*D_==q*q and -1*sb*Q_*4/3/(D_*D_)==cQ/(q*q))
finish('special_c')
