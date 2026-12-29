# Slice q=b=0 = balanced dipole rings of Emparan (hep-th/0402149, N=3) (Section 6.3); map u=ka F(x)/H(x), ka^2=(1-mu^2)/(1-lambda^2), ka<0. l,n,t = lambda, nu, mu
from exact import *
K=Field(['l','n','t']); l,n,t=K.gens; one=K.one
k2=(1-t*t)/(1-l*l); X1=(1-l)/(1+t); X3=(1+l)/(1-t); X2=(n-l)/(n+t); X0=-1*l/t      # roots x_i/ka = images of x=-1,1,-1/nu,oo
check('x1 x3 = 1',k2*X1*X3==one); m2=1/(k2*X0*X2); check('m^2 = 1/(x0 x2) = mu(mu+nu)(1-lambda^2)/((1-mu^2)lambda(lambda-nu))',m2==t*(t+n)*(1-l*l)/((1-t*t)*l*(l-n)))
S=X0+X2-X1-X3; rel=(1-m2)**2-m2*m2*k2*S*S; bal=(1-l)*(1+t)**3*(1+n)**2-(1+l)*(1-t)**3*(1-n)**2
check('(1-m^2)^2-m^4(x0+x2-x1-x3)^2 = (lambda+mu)^3 Bal/(2 lambda^2 (lambda-nu)^2 (mu^2-1)^3)',rel==(l+t)**3*bal/(2*l*l*(l-n)**2*(t*t-1)**3))
K=Field(['x','l','n','t']); x,l_,n_,t_=K.gens; o=K.one; k2_=(1-t_*t_)/(1-l_*l_); Xi=[(1-l_)/(1+t_),(1+l_)/(1-t_),(n_-l_)/(n_+t_),-1*l_/t_]; m2_=1/(k2_*Xi[2]*Xi[3]); H=1-t_*x; F=1+l_*x
gH=m2_*k2_*k2_; gk=gH
for X_ in Xi: gH=gH*(F-X_*H); gk=gk*(1-X_)
check('g(u)H(x)^4 = g(ka) G(x) for u=ka F/H',gH==gk*(1-x*x)*(1+n_*x)); check('(lambda+mu)^4 = -lambda(lambda-nu)(1-lambda^2) g(ka)',(l_+t_)**4==-1*l_*(l_-n_)*(1-l_*l_)*gk)
# the family at q=b=0: P=-w^2 u, a_t=0 etc.
D=polys(); K=Field(['u','v','w','m']); u,v,w,m=K.gens; one=K.one; z=0*one; V={k:subst(K,T,u,v,w,m,z,z,z) for k,T in D.items() if k in('X','at','ap','as','Npp','Nss','Nps','Ntp','Nts','ntt')}
q1=lambda x:x*x+(w-2)*x+1; q2=lambda x:m*m*x*x-(1+m*m-m*m*w)*x+1; gu,gv=q1(u)*q2(u),q1(v)*q2(v); X=V['X']; d=(u-v)**2
G=[[V['ntt']/(gu*gv*X),d*V['Ntp']/(gu*gv*X),d*V['Nts']/(gu*gv*X)],[d*V['Ntp']/(gu*gv*X),d*V['Npp']/(gu*gv*X),d*V['Nps']/(gu*gv*X)],[d*V['Nts']/(gu*gv*X),d*V['Nps']/(gu*gv*X),d*V['Nss']/(gu*gv*X)]]
f=formulas('dipole',dict(u=u,v=v,gu=gu,gv=gv,m=m),one); L=[[f['gtt'],f['gtf'],z],[f['gtf'],f['gff'],z],[z,z,f['gpp']]]
check('q=b=0: ds^2 = -(v/u)(dt+dphi/v)^2 + ... as printed',all(sum((G[i][k]*L[k][j] for k in range(3)),z)==(one if i==j else z) for i in range(3) for j in range(3)))
check('q=b=0: P=-w^2 u, A = m u dpsi',X==(m-1)*(-1*w*w*u) and V['at']==z and V['ap']==z and V['as']/X==f['Apsi'])
finish('special_dip')
