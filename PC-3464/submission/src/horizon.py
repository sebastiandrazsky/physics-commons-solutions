# Section 4.3 on the non-extremal family: surface gravity and horizon area computed from the coefficient lists at v=x2, compared with the printed formulas
# (4.5)-(4.7), and the printed definition of alpha_t (Section 2.2) against data/derived.txt. Random points modulo 2^127-1 (a test of the text; the proof is in 4.3).
from lib import *
rng=random.Random(int(os.environ.get('SEED','7'))); D=polys(); one=Mod(1)
alt=polys(('alphat',),os.path.join(ROOT,'data','derived.txt'))['alphat']
nm={(0,1):'Ntp',(0,2):'Nts',(1,1):'Npp',(1,2):'Nps',(2,2):'Nss'}
dv=lambda T:[(t[0],t[1]-1)+t[2:7]+(t[7]*t[1],) for t in T if t[1]]
cross=lambda a,b:(a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0])
def form(N,a,b): return sum((N[min(i,j),max(i,j)]*a[i]*b[j] for i in range(3) for j in range(3)),Mod(0))
for k in range(1 if os.environ.get('QUICK') else 5):
    while 1:                                                       # (rho,theta) as in Section 3.2: r and x2 rational, m a square root
        e=dict(rho=rnd(rng),theta=rnd(rng)); hp=formulas('horpar',e,one); m=hp['msq'].sqrt()
        if m is not None: break
    r,x2=hp['r'],hp['x2']; w=(r+1)**2/r; x1,x3=-1/r,-r; q,b,u=rnd(rng),rnd(rng),rnd(rng)
    p=formulas('par',dict(w=w,m=m,q=q,b=b),one); p['r']=r; c=p['c']; s=u-x2; pt=(u,x2,w,m,q,c,b)
    check('x2 is a root of q2',m*m*x2*x2-p['T0']*x2+1==Mod(0))
    ta=formulas('tau',p,one); n1=(ta['tau1'],p['pph'],-p['pps']); n2=(ta['tau2'],p['pps'],-p['pph']); de=n1[1]*n2[2]-n1[2]*n2[1]
    dT=tuple(x/de for x in cross(n1,n2)); nu=formulas('nu',dict(p,h=x2),one); nu=(nu['nut'],nu['nuf'],nu['nup']); Tn=sum((dT[i]*nu[i] for i in range(3)),Mod(0))
    N0={i:ev(D[n],pt) for i,n in nm.items()}; N1={i:ev(dv(D[n]),pt) for i,n in nm.items()}; z,z1=ev(D['ntt'],pt),ev(dv(D['ntt']),pt)
    N0[0,0]=z/s**2; N1[0,0]=z1/s**2+2*z/s**3; X=ev(D['X'],pt); P_=X/(m-1); gu=(u-x1)*(u-x3)*(m*m*u*u-p['T0']*u+1)
    hz=formulas('horizon',dict(p,x1=x1,x2=x2,x3=x3,lam2=formulas('charges',p,one)['lam2'],Tnu=Tn),one)
    check('delta^2 = E(E+4m), pd = p_psi^2-p_phi^2',hz['delta']**2==p['E']*(p['E']+4*m) and hz['pd']==de)
    # area density squared = det g(m_i,m_j) g_uu = -N^TT lam^4 de^2/((m-1) w^2 (u-x2)^4 g(u)); it must be (AH2/I^2)/(u-x2)^4 with I = int du/(u-x2)^2
    I=1/(x2-x1)-1/(x2-x3); l2=formulas('charges',p,one)['lam2']; check('(4.6) area from N^{mn}(u,x2)',-form(N0,dT,dT)*l2**2*de**2/((m-1)*w*w*gu)==hz['AH2']/I**2)
    # kappa^2 = -lim g^{vv}(d_v xi^2)^2/(4 xi^2), xi = nu (1-b^2)/T(nu); g_mn nu^m nu^n = (N1(al,al)N1(be,be)-N1(al,be)^2) (v-x2)^2/(g(u)g(v)X^2) with al x be = nu
    al=(nu[1]/nu[0]*-1,one,Mod(0)); be=(-nu[2],Mod(0),nu[0]); assert cross(al,be)==nu
    D1=form(N1,al,al)*form(N1,be,be)-form(N1,al,be)**2
    check('(4.5) surface gravity from N^{mn}',-(w*w*s*s*(1-b*b)**2*D1)/(4*gu*X*X*P_*Tn**2)==hz['kap2'])
    check('(4.7) product',hz['kap2']*hz['AH2']==hz['kAH']**2)
    v=rnd(rng); y=(u,v,w,m,q,c,b); f=formulas('alphat',dict(at=ev(D['at'],y),X=ev(D['X'],y),b=b),one); check('alpha_t of Section 2.2',f['alt']==ev(alt,y))
finish('horizon')
