# Checks for converse.md. Every numerical test of an identity has a control that must fail. Run: python3 check.py > check.out
# Needs sympy, mpmath, numpy, scipy. scipy warns about logarithmic singularities in block 5b; T/P of the spheroid there is compared with its exact value.
# PART 1: Theorems A and B, Corollary C. PART 2: Theorem D and Proposition E.
print("PART 1")
import sympy as sp, mpmath as mp, sys
mp.mp.dps = 40
res=[]
def rep(name, err, ctrl, tol=1e-12):
    ok = abs(err)<tol; cok = abs(ctrl)>1e-6
    res.append(ok and cok)
    print(f"[{'PASS' if ok and cok else 'FAIL'}] {name}: error {mp.nstr(mp.mpf(err),3)}, control {mp.nstr(mp.mpf(ctrl),3)}")
def relerr(a,b): return abs(a-b)/(abs(a)+abs(b)+mp.mpf(10)**-30)

# ---------- 1. Ricci identities behind (3.2)-(3.5), arbitrary metric functions
w,z,t,ph = sp.symbols('w z t phi', positive=True)   # w = varpi
X=[t,ph,w,z]
R_=sp.Rational
nu = R_(1,7)*w**2 - R_(1,5)*z*w**2 + R_(1,9)*z + R_(1,11)*z**2
B  = 1 + R_(1,6)*w**2 + R_(1,8)*z*w**2 - R_(1,13)*z**2
ze = R_(1,3)*w**2*z - R_(1,10)*w**2 + R_(1,12)*z**3
om = R_(1,4)*w**2 + R_(1,5)*z**2 - R_(1,7)*z*w**2
P  = w**2*B**2*sp.exp(-2*nu)
al = sp.exp(2*ze-2*nu)
g = sp.zeros(4)
g[0,0] = -sp.exp(2*nu)+P*om**2; g[0,1]=g[1,0]=-P*om; g[1,1]=P; g[2,2]=al; g[3,3]=al
gi = sp.zeros(4)
gi[0,0]=-sp.exp(-2*nu); gi[0,1]=gi[1,0]=-om*sp.exp(-2*nu); gi[1,1]=1/P-om**2*sp.exp(-2*nu); gi[2,2]=gi[3,3]=1/al
pt={w:R_(7,10),z:R_(4,10)}
N=lambda e: mp.mpf(sp.N(e.subs(pt),40))
Gam=[[[sum(gi[a,d]*(sp.diff(g[d,b],X[c])+sp.diff(g[d,c],X[b])-sp.diff(g[b,c],X[d])) for d in range(4))/2 for c in range(4)] for b in range(4)] for a in range(4)]
Gn=[[[N(Gam[a][b][c]) for c in range(4)] for b in range(4)] for a in range(4)]
dG=lambda a,b,c,d: N(sp.diff(Gam[a][b][c],X[d])) if d>=2 else mp.mpf(0)
def ric(b,c):
    s=mp.mpf(0)
    for a in range(4):
        s+=dG(a,b,c,a)-dG(a,b,a,c)
        for d in range(4): s+=Gn[a][a][d]*Gn[d][b][c]-Gn[a][c][d]*Gn[d][b][a]
    return s
Rc=mp.matrix(4,4)
for b in range(4):
    for c in range(b,4): Rc[b,c]=Rc[c,b]=ric(b,c)
gin=mp.matrix(4,4)
for i in range(4):
    for j in range(4): gin[i,j]=N(sp.sympify(gi[i,j]))
Rs=sum(gin[i,j]*Rc[i,j] for i in range(4) for j in range(4))
n=[N(sp.exp(-nu)), N(om*sp.exp(-nu)),0,0]; f=[0,N(1/sp.sqrt(P)),0,0]
con=lambda u,v: sum(u[i]*v[j]*Rc[i,j] for i in range(4) for j in range(4))
D=sp.diff
lap=lambda F,d: D(F,w,2)+(d-2)*D(F,w)/w+D(F,z,2)
dot=lambda F,G: D(F,w)*D(G,w)+D(F,z)*D(G,z)
A=N(al)
E1=lap(nu,3)+dot(nu,sp.log(B))-w**2*B**2*sp.exp(-4*nu)*dot(om,om)/2
rep("R(n,n) alpha = Lap3 nu + dnu.dlnB - (1/2)w^2B^2e^{-4nu}|dom|^2", relerr(A*con(n,n),N(E1)), relerr(A*con(n,n),N(E1+w**2*B**2*sp.exp(-4*nu)*dot(om,om)/4)))
E2=-lap(B,4)/B
rep("alpha(R^t_t+R^phi_phi) = -Lap4 B/B", relerr(A*(con(f,f)-con(n,n)),N(E2)), relerr(A*(con(f,f)-con(n,n)),N(-lap(B,3)/B)))
E3=w*B*sp.exp(-2*nu)*(lap(om,5)+dot(om,sp.log(B**3*sp.exp(-4*nu))))/2
s3=A*con(n,f)
rep("alpha R(n,e_phi) = (1/2) w B e^{-2nu}(Lap5 om + dln(B^3e^{-4nu}).dom) up to sign", min(relerr(s3,N(E3)),relerr(-s3,N(E3))), relerr(abs(s3),abs(N(w*B*sp.exp(-2*nu)*(lap(om,3)+dot(om,sp.log(B**3*sp.exp(-4*nu))))/2))))
print("   sign of R(n,e_phi) relative to that expression:", '+' if s3*N(E3)>0 else '-')
E4=lap(ze,2)-R_(3,4)*w**2*B**2*sp.exp(-4*nu)*dot(om,om)+dot(nu,nu)
s4=A*(con(f,f)-Rs/2)
rep("alpha G(e_phi,e_phi) = Lap2 zeta - (3/4)w^2B^2e^{-4nu}|dom|^2 + |dnu|^2", relerr(s4,N(E4)), relerr(s4,N(E4+w**2*B**2*sp.exp(-4*nu)*dot(om,om)/4)))
# ---------- 1b. norm of d_t, used in Lemma 3.1: V=-g_tt, div(B grad ln V)/B = 2 al R(xi,xi)/V - V^2 (w B)^{-2}|d(g_tphi/V)|^2
V_=-g[0,0]; print("   V at the test point:", mp.nstr(N(V_),5)); res.append(N(V_)>0)
lhsV=lap(sp.log(V_),3)+dot(sp.log(V_),sp.log(B))
twist=V_**2/(w*B)**2*dot(g[0,1]/V_,g[0,1]/V_)
rV=2*A*Rc[0,0]/N(V_)
rep("div(B d ln V)/B = 2 alpha R(xi,xi)/V - V^2(wB)^{-2}|d(g_tphi/V)|^2", relerr(N(lhsV),rV-N(twist)), relerr(N(lhsV),rV+N(twist)))
Om = 1/(3+w**2+R_(1,3)*z*w); Xx=w*B*sp.exp(-2*nu); v=Xx*(Om-om)
uxi=sp.exp(-nu)/sp.sqrt(1-v**2)*(g[0,0]+Om*g[0,1])
form=lambda s:(1-Xx**2*om**2+s*Xx**2*Om*om)**2/((1-v**2)*(1-Xx**2*om**2))
rep("(u.xi)^2/V = (1-X^2om^2+X^2 Om om)^2/((1-v^2)(1-X^2om^2))", relerr(N(uxi**2/V_),N(form(1))), relerr(N(uxi**2/V_),N(form(-1))))
th=-(1+w**2+z**2)**R_(-1,2)
rep("Lap3 of -(1+r^2)^{-1/2} = 3(1+r^2)^{-5/2}", relerr(N(lap(th,3)),N(3*(1+w**2+z**2)**R_(-5,2))), relerr(N(lap(th,3)),N(3*(1+w**2+z**2)**R_(-3,2))))
# ---------- 2. acceleration of a circular flow with arbitrary Omega
Om = 1/(3+w**2+R_(1,3)*z*w)
Xx = w*B*sp.exp(-2*nu); La=Om-om; v=Xx*La
ut= sp.exp(-nu)/sp.sqrt(1-v**2)
uu=[ut,Om*ut,0,0]
ul=[g[0,0]*uu[0]+g[0,1]*uu[1], g[1,0]*uu[0]+g[1,1]*uu[1]]
for c,xc in ((2,w),(3,z)):
    # a_c = -(1/2) d_c g_ab u^a u^b
    ac=-sum(D(g[a,b],xc)*uu[a]*uu[b] for a in range(2) for b in range(2))/2
    S=(La**2*Xx*D(Xx,xc)-Xx**2*La*D(om,xc))/(1-v**2)
    rep(f"-a = -dnu + [La^2 X dX - X^2 La dom]/(1-v^2), component {xc}", relerr(N(-ac),N(-D(nu,xc)+S)), relerr(N(-ac),N(-D(nu,xc)+S+Xx**2*La*D(Om,xc))))
dN=lambda F,xc:N(D(F,xc))
for xc in (w,z):
    lhs=N(-D(nu,xc)+(La**2*Xx*D(Xx,xc)-Xx**2*La*D(om,xc))/(1-v**2)); tw=N(ut*ul[1])*dN(Om,xc); lu=N(D(ut,xc)/ut)
    rep(f"(3.6b) right side of (3.6) = d ln u^t - u^t u_phi dOm, component {xc}", relerr(lhs,lu-tw), relerr(lhs,lu))
rep("u^t e^nu = (1-v^2)^{-1/2} normalisation u.u=-1", relerr(-1,N(ul[0]*uu[0]+ul[1]*uu[1])), relerr(-1,N(1.01*(ul[0]*uu[0]+ul[1]*uu[1]))))

# ---------- 3. Kerr in the quasi-isotropic gauge
M,a=mp.mpf('0.31'),mp.mpf('0.2')
def kerr(M,a):
    ka=(M*M-a*a)/4
    def base(w,z):
        rt=mp.sqrt(w*w+z*z); c2=z*z/rt**2; s2=1-c2
        r=rt+M+ka/rt; De=r*r-2*M*r+a*a; Si=r*r+a*a*c2; Aa=(r*r+a*a)**2-De*a*a*s2
        return rt,r,De,Si,Aa
    nuK=lambda w,z: (lambda b: mp.log(b[3]*b[2]/b[4])/2)(base(w,z))
    BK =lambda w,z: 1-ka/(w*w+z*z)
    omK=lambda w,z: (lambda b: 2*a*M*b[1]/b[4])(base(w,z))
    zeK=lambda w,z: (lambda b: mp.log(b[3]/b[0]**2)/2)(base(w,z))+nuK(w,z)
    return nuK,BK,omK,zeK,ka
nuK,BK,omK,zeK,ka=kerr(M,a)
p0=(mp.mpf('0.9'),mp.mpf('0.7'))
d=lambda F,i,j,p=p0: mp.diff(F,p,(i,j))
def lapn(F,dim,p=p0): return d(F,2,0,p)+(dim-2)*d(F,1,0,p)/p[0]+d(F,0,2,p)
def dotn(F,G,p=p0): return d(F,1,0,p)*d(G,1,0,p)+d(F,0,1,p)*d(G,0,1,p)
def vac(nuK,BK,omK,zeK,p=p0):
    lnB=lambda w,z: mp.log(BK(w,z)); W=p[0]
    q=W**2*BK(*p)**2*mp.exp(-4*nuK(*p))*dotn(omK,omK,p)
    lC=lambda w,z: mp.log(BK(w,z)**3)-4*nuK(w,z)
    return [lapn(nuK,3,p)+dotn(nuK,lnB,p)-q/2, lapn(BK,4,p), lapn(omK,5,p)+dotn(omK,lC,p), lapn(zeK,2,p)-mp.mpf(3)/4*q+dotn(nuK,nuK,p)]
r1=vac(nuK,BK,omK,zeK); r2=vac(nuK,BK,lambda w,z:1.1*omK(w,z),zeK)
rep("Kerr solves the four vacuum equations", max(abs(x) for x in r1), max(abs(x) for x in r2))
J=a*M
flux=lambda rr: 2*mp.pi*rr**2*mp.quad(lambda th: mp.sin(th)*(rr*mp.sin(th))**2*BK(rr*mp.sin(th),rr*mp.cos(th))**3*mp.exp(-4*nuK(rr*mp.sin(th),rr*mp.cos(th)))*mp.diff(lambda x: omK(x*mp.sin(th),x*mp.cos(th)),rr),[0,mp.pi/2,mp.pi])
mp.mp.dps=20
rep("flux of w^2B^3e^{-4nu} d om through a sphere = -16 pi J", relerr(flux(mp.mpf(2)),-16*mp.pi*J), relerr(flux(mp.mpf(2)),-8*mp.pi*J),1e-10)
# flux of (4.7) through the sphere |x-z0 e_z|=rr: 4 pi M if it encloses the centre of Kerr, else 0
def fl47(z0,rr,c=1):
    def f(th):
        s_,c_=mp.sin(th),mp.cos(th); P_=lambda x:(x*s_,z0+x*c_); p_=P_(rr)
        dn=lambda F: mp.diff(lambda x:F(*P_(x)),rr)
        return s_*(BK(*p_)*dn(nuK)-c*mp.mpf(1)/2*p_[0]**2*BK(*p_)**3*mp.exp(-4*nuK(*p_))*omK(*p_)*dn(omK))
    return 2*mp.pi*rr**2*mp.quad(f,[0,mp.pi/4,mp.pi/2,3*mp.pi/4,mp.pi])
f1=fl47(mp.mpf('0.3'),mp.mpf(1)); f2=fl47(mp.mpf(3),mp.mpf(1)); f3=fl47(mp.mpf('0.3'),mp.mpf(1),0)
rep("(4.7) flux through a displaced sphere around the centre = 4 pi M", relerr(f1,4*mp.pi*M), relerr(f2,4*mp.pi*M),1e-9)
rep("(4.7) flux through a sphere without the centre = 0 (control: the sphere around it)", abs(f2)/(4*mp.pi*M), abs(f1)/(4*mp.pi*M),1e-9)
rep("(4.7) the dragging term is needed", relerr(f1,4*mp.pi*M), relerr(f3,4*mp.pi*M),1e-9)
# theta-derivatives of Phi_K, zeta_K : size a^2
for name,fun,pw in (("nu_K/M",lambda M,a:(lambda K:(lambda w,z:K[0](w,z)/M))(kerr(M,a)),3),("zeta_K",lambda M,a:kerr(M,a)[3],2)):
    th=mp.mpf('0.8')
    val=lambda M,a,r: mp.diff(lambda x: fun(M,a)(r*mp.sin(x),r*mp.cos(x)),th)
    r_a=[val(mp.mpf('0.01'),x,mp.mpf(2))/x**2 for x in (mp.mpf('0.02'),mp.mpf('0.01'))]
    r_r=[val(mp.mpf('0.01'),mp.mpf('0.02'),r)*r**pw for r in (mp.mpf(200),mp.mpf(400))]
    rep(f"d_theta {name} = O(a^2 r^-{pw}) (ratios a, r)", max(abs(r_a[0]/r_a[1]-1),abs(r_r[0]/r_r[1]-1)), abs(2*r_r[0]/r_r[1]-1),1e-2)
mp.mp.dps=30
# ---------- 4. exterior map F: formulas (6.2)
fk=[mp.mpf('0.05'),mp.mpf('-0.04'),mp.mpf('0.03')]
F =lambda s: s+sum(c*s**(-k-1) for k,c in enumerate(fk))
F1=lambda s: 1-sum((k+1)*c*s**(-k-2) for k,c in enumerate(fk))
EE=lambda s: s*F1(s)-F(s)
E1_=lambda s: mp.diff(EE,s)
rr,th=mp.mpf('1.7'),mp.mpf('0.9')
S_=lambda th: rr*mp.expjpi(th/mp.pi)
pull=lambda K: (lambda th: K(F(S_(th)).imag,F(S_(th)).real))
s0=S_(th); FF=F(s0); 
def chain(K):
    gw,gz=d(K,1,0,(FF.imag,FF.real)),d(K,0,1,(FF.imag,FF.real))
    rot=FF.real*gw-FF.imag*gz; iE=mp.mpc(0,1)*EE(s0)
    return rot+gz*iE.real+gw*iE.imag
rep("D nu = (d_theta nu_K)(F) + dnu_K(F)[iE]", relerr(mp.diff(pull(nuK),th),chain(nuK)), relerr(mp.diff(pull(nuK),th),chain(nuK)*1.01),1e-10)
zet=lambda th: pull(zeK)(th)+mp.log(abs(F1(S_(th))))
rep("D zeta = (d_theta zeta_K)(F)+dzeta_K(F)[iE]-Im(E'/F')", relerr(mp.diff(zet,th),chain(zeK)-(E1_(s0)/F1(s0)).imag), relerr(mp.diff(zet,th),chain(zeK)+(E1_(s0)/F1(s0)).imag),1e-10)
# flat space M=0: F+kappa/F = s gives nu=0, zeta=0
aa=mp.mpf('0.3'); K0=kerr(mp.mpf(0),aa); kk=K0[4]
Fl=lambda s:(s+mp.sqrt(s-2*mp.sqrt(mp.mpc(kk)))*mp.sqrt(s+2*mp.sqrt(mp.mpc(kk))))/2
q=Fl(s0); z0=K0[3](q.imag,q.real)+mp.log(abs(mp.diff(Fl,s0)))
rep("M=0: nu_K=0 and zeta_K(F)+ln|F'|=0", max(abs(z0),abs(K0[0](q.imag,q.real))), K0[3](q.imag,q.real),1e-10)

# ---------- 5. Newtonian identities on Maclaurin spheroids (exact interior potential)
def macl(e,rho=mp.mpf(1),a=mp.mpf(1)):
    c=a*mp.sqrt(1-e*e); se=mp.sqrt(1-e*e)
    A1=se/e**3*mp.asin(e)-(1-e*e)/e**2; A3=2/e**2-2*se/e**3*mp.asin(e)
    pr=mp.pi*rho
    s=2*pr*(A1-A3*c*c/a**2)          # Omega^2
    Mm=mp.mpf(4)/3*mp.pi*rho*a*a*c; Q=Mm/5*(c*c-a*a)
    wc=2*pr*(A3-A1)                   # w = wc x z inside
    # m = rho/|dW| dS = rho/(-W_z) dx' on each half; -W_z=2 pr A3 z
    def I(fun): # integral of fun(varpi,z) dm, both halves
        return 2*mp.quad(lambda x: 2*mp.pi*x*fun(x,c*mp.sqrt(1-x*x/a**2))*rho/(2*pr*A3*c*mp.sqrt(1-x*x/a**2)),[0,a/2,a])
    return dict(s=s,M=Mm,Q=Q,wc=wc,I=I,A=2*pr*A3,Iner=mp.mpf(2)/5*Mm*a*a,A1=A1,A3=A3,c=c,a=a,pr=pr,rho=rho)
for e in (mp.mpf('0.3'),mp.mpf('0.8')):
    m_=macl(e); s=m_['s']; wc=m_['wc']
    lhs=-m_['Q']; r=m_['I'](lambda x,z:(wc+s)*x*x/2*z*z); r0=m_['I'](lambda x,z:s*x*x/2*z*z)
    rep(f"Maclaurin e={e}: -Q = int m (w xz + x^2z^2 Omega^2)", relerr(lhs,r), relerr(lhs,r0),1e-10)
    T2=s*m_['Iner']; r=m_['I'](lambda x,z: m_['A']*z*z*x*x*s)
    rep(f"Maclaurin e={e}: int rho w^2 Omega^2 = int m(-zPhi_z)w^2 Omega^2", relerr(T2,r), relerr(T2,m_['I'](lambda x,z: 2*m_['pr']*m_['A1']*z*z*x*x*s)),1e-10)
    print(f"   -Q={mp.nstr(-m_['Q'],6)} >= T/A={mp.nstr(T2/2/m_['A'],6)}: {-m_['Q']>=T2/2/m_['A']};  w/(xz)={mp.nstr(wc,5)}>0")
    res.append(-m_['Q']>=T2/2/m_['A'] and wc>0)
m_=macl(mp.mpf('0.001')); rat=-m_['M']*m_['Q']/(m_['s']*m_['Iner']**2)*m_['M']   # times M/R
rep("slow rotation: (-MQ/J^2)(M/R) = 25/8", relerr(rat,mp.mpf(25)/8), relerr(rat,mp.mpf(5)/4),1e-5)
# ---------- 5b. (1.2a) for homogeneous bodies |z|<Z(w), w<1, rho=1. Potential gradient from the surface; S from h=0 on the surface.
import numpy as np
from scipy.special import ellipkm1, ellipe
from scipy.integrate import quad as sq
def body(Z,dZ):
    def ker(w,wp,Y):
        s2=(w+wp)**2+Y*Y; m=min(4*w*wp/s2,1.); m1=max(((w-wp)**2+Y*Y)/s2,1e-32); K,E=ellipkm1(m1),ellipe(m)
        return 4*K/np.sqrt(s2), 4/np.sqrt(s2)*(2*(K-E)/m-K) if m>1e-6 else 0.
    def q(f,w):
        t0=np.arcsin(min(w,1.)); return sum(sq(lambda t:f(np.sin(t))*np.sin(t)*np.cos(t),a,b,epsabs=1e-11,epsrel=1e-10,limit=400)[0] for a,b in ((0,t0),(t0,np.pi/2)))
    Pz=lambda w,z:q(lambda y:ker(w,y,z+Z(y))[0]-ker(w,y,z-Z(y))[0],w)
    Pw=lambda w,z:q(lambda y:dZ(y)*(ker(w,y,z-Z(y))[1]+ker(w,y,z+Z(y))[1]),w)
    x_,g_=np.polynomial.legendre.leggauss(40); t_=np.pi/4*(1+x_); W=np.sin(t_); dA=2*np.pi*W*np.cos(t_)*g_*np.pi/4
    zz=Z(W); pz=np.array([Pz(a,b) for a,b in zip(W,zz)]); pw=np.array([Pw(a,b) for a,b in zip(W,zz)])
    S=-(pw+pz*dZ(W))/W; I_=lambda f:np.sum(f*dA)
    T=I_(zz*W**2*S); P=I_(W**2*S*abs(pz)); mQ=-2*I_(zz**3/3-W**2*zz/2)
    r27=I_((W*zz*(zz*pw-W*pz)+W**2*zz**2*S)/abs(pz))
    M_=2*I_(zz); In=2*I_(W**2*zz); J_=2*I_(W**2*zz*np.sqrt(abs(S)))
    return dict(S=S,T=T,P=P,mQ=mQ,r27=r27,M=M_,I=In,J=J_,Pz=Pz,A=max(-pz/zz),w=min((zz*pw-W*pz)/(W*zz)))
def sph_(c): return body(lambda w:c*np.sqrt(np.maximum(1-w*w,0)),lambda w:-c*w/np.sqrt(np.maximum(1-w*w,1e-300)))
lens=body(lambda w:.3*(1-w*w),lambda w:-.6*w); ob=sph_(.6); pro=sph_(1.3)
ml=macl(mp.mpf('0.8'))
rep("(1.2a) spheroid c=.6: T^2/P = T/A, A exact", abs(ob['T']/ob['P']*float(ml['A'])-1), abs(ob['T']/ob['P']*float(2*ml['pr']*ml['A1'])-1),1e-6)
rep("(2.7) sharp-edged body", abs(lens['r27']/lens['mQ']-1), abs((lens['mQ']-.5*lens['r27'])/lens['mQ']),1e-4)
for nm,b_ in (("sharp-edged body",lens),("spheroid c=.6",ob)):
    k1=b_['mQ']>=b_['T']**2/b_['P'] and b_['M']*b_['mQ']/b_['J']**2>=b_['M']*b_['T']/(2*b_['I']*b_['P']) and min(b_['S'])>0 and b_['w']>0
    print(f"   {nm}: min S={min(b_['S']):.3f}, min w/(xz)={b_['w']:.3f}, -Q={b_['mQ']:.5f} >= T^2/P={b_['T']**2/b_['P']:.5f}, -MQ/J^2={b_['M']*b_['mQ']/b_['J']**2:.4f} >= MT/(2IP)={b_['M']*b_['T']/(2*b_['I']*b_['P']):.4f}: {k1}"); res.append(bool(k1))
k2=pro['mQ']<pro['T']**2/pro['P'] and max(pro['S'])<0
print(f"   control, prolate c=1.3: S={max(pro['S']):.3f}, -Q={pro['mQ']:.4f} < T^2/P={pro['T']**2/pro['P']:.4f}, (1.2a) fails as it must: {k2}"); res.append(bool(k2))
gr=lambda b_,Z:[-b_['Pz'](1-d_,Z(1-d_)*1e-2)/(Z(1-d_)*1e-2) for d_ in (1e-3,1e-4)]
g1=gr(lens,lambda w:.3*(1-w*w)); g2=gr(ob,lambda w:.6*np.sqrt(1-w*w)); pred=2*(2*.6/1.36)*np.log(10)
rep(f"edge: growth of -Phi_z/z per decade {g1[1]-g1[0]:.3f}, formula {pred:.3f} (control: spheroid)", abs((g1[1]-g1[0])/pred-1), abs((g2[1]-g2[0])/pred-1),2e-2)
# ---------- 6. slow differential rotation of an n=1 polytrope and of a mixed law f(h)=j0+k h
mp.mp.dps=16
import numpy as np
from scipy.integrate import solve_ivp, quad
def slow(j0,k,s):
    # background: Phi'' + 2Phi'/r = -4pi f(h), h=Phi-c, h(0)=1, surface h=0 ; f=j0+k h
    fpi=4*np.pi
    def rhs(r,y):
        h,hp,ch,cp,wp_,wpp,_=y
        # ch: homogeneous l=2, w_: particular l=2 solution with source f' * s2(r)
        ff=j0+k*h
        r_=max(r,1e-12)
        S=fpi*k*s2(r_)
        return [hp,-2*hp/r_-fpi*ff,cp,-2*cp/r_+6*ch/r_**2-fpi*k*ch,wpp,-2*wpp/r_+6*wp_/r_**2-fpi*k*wp_-S,0]
    # Y=xz/r^2 part of xz s: projection; int Y^2 = 4pi/15
    x_,wt=np.polynomial.legendre.leggauss(60)
    def s2(r): # coefficient of Y in  x z s(varpi)
        return r*r*(15/2.)*0.5*np.sum(wt*x_**2*(1-x_**2)*s(r*np.sqrt(1-x_**2)))
    r0=1e-3
    ev=lambda r,y:y[0]; ev.terminal=True
    sol=solve_ivp(rhs,[r0,50],[1-fpi*(j0+k)*r0**2/6,-fpi*(j0+k)*r0/3,r0**2,2*r0,0,0,0],events=ev,rtol=1e-11,atol=1e-14,dense_output=True)
    R=sol.t[-1]; h,hp,ch,cp,wq,wqp,_=sol.y[:,-1]
    # exterior w = K Y r^-3 ; jump: w'(R-) - w'(R+) = 4pi j0/|hp| (w + s2(R))
    c0=fpi*j0/abs(hp)
    # interior w = wq + al*ch ; w'(R+) = -3 w/R
    al_=-(wqp+3*wq/R-c0*(wq+s2(R)))/(cp+3*ch/R-c0*ch)
    wR=wq+al_*ch; K=wR*R**3; Q=-K/3
    dens=lambda r:(lambda y:k*(y[4]+al_*y[2]+s2(r))*r**4)(sol.sol(r))
    I=(quad(dens,r0,R,epsabs=1e-13,epsrel=1e-11,limit=400)[0]+j0/abs(hp)*(wR+s2(R))*R**4)*4*np.pi/15
    I0=(quad(lambda r:k*s2(r)*r**4,r0,R)[0]+j0/abs(hp)*s2(R)*R**4)*4*np.pi/15
    chi=[sol.sol(r)[2] for r in np.linspace(r0,R,200)]
    U=[-sol.sol(r)[1] for r in np.linspace(r0,R,200)]
    ratio=np.array(chi)/np.array(U)
    wmin=min((sol.sol(r)[4]+al_*sol.sol(r)[2]) for r in np.linspace(r0,R,200))
    # Green identity with chi: exterior flux of w against chi
    Gl=(quad(lambda r:4*np.pi*k*s2(r)*sol.sol(r)[2]*r*r,r0,R,epsrel=1e-11,limit=400)[0]+c0*s2(R)*ch*R*R)
    Gr=R*R*(wR*(cp-c0*ch)+3*wR/R*ch)
    return Q,I,I0,min(chi),np.all(np.diff(ratio)>0),wmin,Gl,Gr
for (j0,k,nm) in ((0.,1.,"n=1 polytrope"),(0.3,0.5,"law with density jump")):
    for s in (lambda x:1+0*x, lambda x:1/(1+20*x**2)**2):
        Q,I,I0,cm,mono,wmin,Gl,Gr=slow(j0,k,s)
        rep(f"slow rotation, {nm}, Omega^2(0.3)={s(0.3):.3f}: -Q = int m0(w xz+x^2z^2Om^2)", abs(-Q-I)/abs(Q), abs(-Q-I0)/abs(Q),1e-5)
        rep("   Green identity with chi Y", abs(Gl-Gr)/abs(Gl), abs(Gl+Gr)/abs(Gl),1e-6)
        ok=(cm>0 and mono and wmin>=-1e-12 and Q<0); res.append(bool(ok)); print("   chi>0, chi/U increasing, w>=0, Q<0:",bool(ok))
# ---------- 7. annulus norm identity
mp.mp.dps=20
Ef=lambda s: 2*mp.mpf('0.05')*s**-2+6*mp.mpf('-0.04')*s**-3+12*mp.mpf('0.03')*s**-4
nrm=lambda fn: mp.quad(lambda r: mp.quad(lambda t: r*fn(Ef(r*mp.expj(t)))**2,[0,mp.pi,2*mp.pi]),[1.5,3])
rep("annulus: ||E'||^2 = 2||Im E'||^2", relerr(nrm(abs),2*nrm(mp.im)), relerr(nrm(abs),nrm(mp.im)),1e-10)
# ---------- 8. identity (5.5): ball r<1, h=1-r^2, rho=j0+k h, Psi generic
j0,k=0.3,0.5
xg,wg=np.polynomial.legendre.leggauss(40)
def ball(fun): # int fun(varpi,z) dx over the unit ball
    r=(xg+1)/2; tot=0.
    for ri,wi in zip(r,wg/2): tot+=2*np.pi*wi*ri**2*np.sum(wg*fun(ri*np.sqrt(1-xg**2),ri*xg))
    return tot
sph=lambda fun: 2*np.pi*np.sum(wg*fun(np.sqrt(1-xg**2),xg))
Pw=lambda w,z:2*w*z+4*w**3+2*w*z**2; Pz=lambda w,z:w**2+2*z*w**2   # Psi=w^2 z+w^4+z^2 w^2
rho_=lambda w,z:j0+k*(1-w*w-z*z)
dm=lambda f:k*ball(f)+j0/2*sph(f)                                  # |h_r|=2 at r=1
lhs=ball(lambda w,z:rho_(w,z)*w*Pw(w,z))
a1=-dm(lambda w,z:z*w*Pw(w,z)*(-2*z)); a2=dm(lambda w,z:Pz(w,z)*z*w*(-2*w))+ball(lambda w,z:Pz(w,z)*2*z*rho_(w,z))
rep("(5.5) on a ball with density jump", abs(lhs-a1-a2)/abs(lhs), abs(lhs-a1)/abs(lhs), 1e-10)
part1=all(res); print("PART 1", "ALL PASS" if part1 else "SOME FAILED", len(res))

print("PART 2")
import sympy as sp, numpy as np, random
from scipy.integrate import quad, dblquad, solve_ivp
from scipy.optimize import brentq
random.seed(3); ok=True
def rep(name,good,bad,tol,badmin):
    global ok
    p=abs(good)<tol and abs(bad)>badmin; ok&=p
    print(("PASS " if p else "FAIL ")+f"{name}: residual {float(good):.2e}, control {float(bad):.2e}")

# ---------- 1. field equations (D2.2)-(D2.5), acceleration (D2.6): generic functions, random jets
t,x,z,ph=sp.symbols('t x z ph',real=True); X=[t,x,z,ph]
nu,za,be,om,Om=[sp.Function(n)(x,z) for n in('nu','za','be','om','Om')]
N,A,B=sp.exp(nu),sp.exp(za),sp.exp(be)
g=sp.zeros(4); g[0,0]=-N**2+B**2*x**2*om**2; g[0,3]=g[3,0]=-B**2*x**2*om; g[3,3]=B**2*x**2; g[1,1]=g[2,2]=A**2
gi=sp.zeros(4); gi[0,0]=-1/N**2; gi[0,3]=gi[3,0]=-om/N**2; gi[3,3]=1/(B*x)**2-om**2/N**2; gi[1,1]=gi[2,2]=1/A**2
jets={}
for f in(nu,za,be,om,Om):
    for i in range(3):
        for j in range(3-i):
            d=f
            if i: d=sp.diff(d,x,i)
            if j: d=sp.diff(d,z,j)
            jets[d]=sp.Rational(random.randint(-9,9),30)
pt={x:sp.Rational(7,10),z:sp.Rational(3,10)}
order=sorted(jets,key=lambda d:-(d.derivative_count if isinstance(d,sp.Derivative) else 0))
def ev(e): return sp.N(e.doit().subs([(d,jets[d]) for d in order]).subs(pt),30)
G=[[[sum(gi[a,d]*(sp.diff(g[d,b],X[c])+sp.diff(g[d,c],X[b])-sp.diff(g[b,c],X[d])) for d in range(4))/2 for c in range(4)] for b in range(4)] for a in range(4)]
def ric(b,c): return sum(sp.diff(G[a][b][c],X[a])-sp.diff(G[a][b][a],X[c]) for a in range(4))+sum(G[a][a][d]*G[d][b][c]-G[a][c][d]*G[d][b][a] for a in range(4) for d in range(4))
R={(i,j):ev(ric(i,j)) for (i,j) in[(0,0),(0,3),(3,3),(1,1),(2,2)]}; R[3,0]=R[0,3]
gn=g.applyfunc(ev); gin=gi.applyfunc(ev)
Rs=sum(gin[i,j]*R[i,j] for (i,j) in R)
T={k:(R[k]-gn[k]*Rs/2)/(8*sp.pi.n(30)) for k in R}
n=[ev(1/N),0,0,ev(om/N)]; ep=[0,0,0,ev(1/(B*x))]
con=lambda a,b:sum(T[i,j]*a[i]*b[j] for i in(0,3) for j in(0,3))
E=con(n,n); jj=-con(n,ep); Sph=con(ep,ep); Srz=(T[1,1]+T[2,2])/ev(A)**2; S=Sph+Srz
q=N*B; lam=B*x/N; pi=sp.pi.n(30)
div=lambda a,f:sp.diff(x*a*sp.diff(f,x),x)/x+sp.diff(a*sp.diff(f,z),z)
gr=lambda f:sp.diff(f,x)**2+sp.diff(f,z)**2
A2,qn,ln=ev(A**2),ev(q),ev(lam)
r=ev(div(q,nu))-qn*(4*pi*A2*(E+S)+ev(lam**2*gr(om))/2); rep("(D2.2) lapse",r,r+qn*ev(lam**2*gr(om))/4,1e-20,1e-4)
r=ev(div(q*lam**2,om))+16*pi*qn*A2*ln*jj; rep("(D2.3) dragging",r,r-qn*A2*ln*jj,1e-20,1e-4)
r=ev(sp.diff(q,x,2)+sp.diff(q,z,2)+2*sp.diff(q,x)/x)-8*pi*qn*A2*Srz; rep("(D2.4) q",r,ev(sp.diff(q,x)/x),1e-20,1e-4)
f=za+nu; r=ev(sp.diff(f,x,2)+sp.diff(f,z,2))-8*pi*A2*Sph-ev(sp.Rational(3,4)*lam**2*gr(om)-gr(nu)); rep("(D2.5) A",r,r+ev(lam**2*gr(om))/4,1e-20,1e-4)
U=lam*(Om-om); Ga2=1/(1-U**2); ut2=Ga2/N**2
for v,nm in((x,'w'),(z,'z')):
    # acceleration with Om frozen: a_i=-(1/2)u^a u^b d_i g_ab
    a=-ut2*(sp.diff(g[0,0],v)+2*Om*sp.diff(g[0,3],v)+Om**2*sp.diff(g[3,3],v))/2
    b=sp.diff(nu,v)-Ga2*U**2*sp.diff(sp.log(lam),v)+Ga2*U*lam*sp.diff(om,v)
    r=ev(a-b); rep("(D2.6) acceleration "+nm,r,ev(a-b+Ga2*U*lam*sp.diff(om,v)/2),1e-20,1e-5)
# Komar form (E1)
c=sp.Rational(1,7)
r=ev(div(q,nu)-(sp.diff(x*q*lam**2*(om-c)*sp.diff(om,x),x)/x+sp.diff(q*lam**2*(om-c)*sp.diff(om,z),z))/2)-4*pi*qn*A2*(E+S+2*ln*ev(om-c)*jj)
rep("(E1) flux form",r,r+qn*A2*ln*jj,1e-20,1e-4)

# Kerr: g_phiphi/sin^2(theta) for r>0 (Section 10). Positive for M>=0, also for |a|>M; control M<0
gpp=lambda M,a,r,s2: r*r+a*a+2*M*a*a*r*s2/(r*r+a*a*(1-s2))
grid=[(a,r,s2) for a in(.1,.5,1.,2.,5.) for r in np.logspace(-4,2,61) for s2 in np.linspace(0,1,41)]
lo=min(gpp(M,*u)/(u[0]**2+u[1]**2) for M in(0.,.3,1.) for u in grid); lc=min(gpp(-.3,*u)/(u[0]**2+u[1]**2) for u in grid)
p=lo>=1-1e-12 and lc<0; ok&=p; print("PASS" if p else "FAIL",f"Kerr g_phiphi>0 for M>=0, r>0: min of g_phiphi/((r^2+a^2) sin^2)={lo:.3f}, control M<0: {lc:.2e}")

# ---------- 2. rotation commutator
y=sp.symbols('y'); a_,b_=sp.Function('a')(x,y,z),sp.Function('b')(x,y,z)
L=lambda f:z*sp.diff(f,y)-y*sp.diff(f,z); dot=lambda f,h:sum(sp.diff(f,s)*sp.diff(h,s) for s in(x,y,z))
r=sp.simplify(dot(a_,L(b_))+dot(L(a_),b_)-L(dot(a_,b_))); print("PASS" if r==0 else "FAIL","commutator identity (D5.3)"); ok&=(r==0)

# ---------- 3. Kerr in Weyl coordinates (Lemma D2)
def nuK(e,al,s,th):
    rho,zz=s*np.sin(th),s*np.cos(th); d2=e*e-al*al
    X2=(s*s+d2+np.sqrt((s*s+d2)**2-4*d2*zz*zz))/2; Xx=np.sqrt(X2); r=Xx+e; c2=(zz/Xx)**2
    D=r*r-2*e*r+al*al; Sg=r*r+al*al*c2
    return .5*np.log(D*Sg/((r*r+al*al)**2-al*al*D*(1-c2))), abs(np.sqrt(D*(1-c2))-rho)
def weyl(e,al,s,th,sg):  # |varpi_K - s sin(theta)| with X from (D3.2); control: sg=-1 changes the sign of delta
    zz=s*np.cos(th); d2=e*e-al*al; q2=s*s+sg*d2; X2=(q2+np.sqrt(q2*q2-4*sg*d2*zz*zz))/2; r=np.sqrt(X2)+e
    return abs(np.sqrt((r*r-2*e*r+al*al)*(1-zz*zz/X2))-s*np.sin(th))
rep("(D3.2) Weyl radius",max(weyl(.1,.2,s,.7,1) for s in(1.3,2.)),min(weyl(.1,.2,s,.7,-1) for s in(1.3,2.)),1e-12,1e-3)
rat=[];ctl=[]
for k in range(1,6):
    e=10.**(-k/2.-.5); al=e**.5
    dth=max(abs(nuK(e,al,s,th+1e-3)[0]-nuK(e,al,s,th-1e-3)[0])/2e-3 for s in(1.25,1.6,2.) for th in np.linspace(.1,1.5,15))
    rat.append(dth/(e*(e*e+al*al))); ctl.append(dth/e**3)
print("     |d_theta nu|/(e(e^2+al^2)) for al=e^(1/2):",np.round(rat,3)," control /e^3:",["%.0e"%c for c in ctl])
b=max(rat)<5 and ctl[-1]>1e2; ok&=b; print("PASS" if b else "FAIL","Lemma D2 scaling")

# ---------- 4. chain rule Lemma D7, h=1-w^2(1+.3 w^2)-1.7z^2-.4 w^2 z^2, law with jump at surface and at s=.35
h=lambda w,Z:1-w*w*(1+.3*w*w)-1.7*Z*Z-.4*w*w*Z*Z
hw=lambda w,Z:-2*w-1.2*w**3-.8*w*Z*Z; hz=lambda w,Z:-3.4*Z-.8*w*w*Z
wm=lambda s:np.sqrt((-1+np.sqrt(1+1.2*(1-s)))/.6); Zs=lambda w,s:np.sqrt(max(0,(1-w*w*(1+.3*w*w)-s)/(1.7+.4*w*w)))
fr=lambda w,Z:Z*(1+w*w-Z*Z*w); frw=lambda w,Z:Z*(2*w-Z*Z); frz=lambda w,Z:1+w*w-3*Z*Z*w  # f=y*fr
# <L f>: L(y F)=z F+ (y^2/w) z F_w - y^2 F_z -> angular mean with y^2->w^2/2
Lf=lambda w,Z:Z*fr(w,Z)+w*Z*frw(w,Z)/2-w*w*frz(w,Z)/2
def lay(s): return -dblquad(lambda Z,w:2*np.pi*w*2*Lf(w,Z),0,wm(s),0,lambda w:Zs(w,s),epsabs=1e-10)[0]
def srf(s,k=1.): return 2*quad(lambda w:2*np.pi*w*(w/2)*fr(w,Zs(w,s))*(Zs(w,s)*hw(w,Zs(w,s))-k*w*hz(w,Zs(w,s)))/(-hz(w,Zs(w,s))),0,wm(s),epsabs=1e-10,limit=200)[0]
j0,j1=.8,.5; ls=j0*lay(0)+j1*lay(.35); rep("Lemma D7 chain rule",ls-j0*srf(0)-j1*srf(.35),ls-j0*srf(0,1.05)-j1*srf(.35,1.05),1e-7,1e-3)

# ---------- 5. identity (D5.6) behind Lemma D9: int_0^Z W_w dz = Z W_w(Z)+Z Z' W_z(Z)-K'
W=lambda w,Z:w*w*(1+w)/2+.1*w**2*Z*Z; Ww=lambda w,Z:w+1.5*w*w+.2*w*Z*Z; Wz=lambda w,Z:.2*w*w*Z
K=lambda w:quad(lambda s:s*Wz(w,s),0,Zs(w,0))[0]
w0=.5; Z=Zs(w0,0); Zp=-hw(w0,Z)/hz(w0,Z); Kp=(K(w0+1e-4)-K(w0-1e-4))/2e-4
l=quad(lambda s:Ww(w0,s),0,Z)[0]; rep("(D5.6)",l-(Z*Ww(w0,Z)+Z*Zp*Wz(w0,Z)-Kp),l-(Z*Ww(w0,Z)-Kp),1e-7,1e-3)

# ---------- 6. identity (D5.4) at e=0 for a Maclaurin spheroid (rho=1, a=1, c=.8), exact and not slow
a,cc=1.,.8
I0=lambda l:quad(lambda s:np.tan(s)*0+2/((a*a+l+s*s)*1.0),0,np.inf)[0]
def ints(l):  # A_i(l)=a^2 c int_l^inf du/((a_i^2+u) D(u)); u=c-shift, closed by substitution s^2=c^2+u
    s0=np.sqrt(cc*cc+l); E2=a*a-cc*cc; E1=np.sqrt(E2)
    at=np.arctan(E1/s0)
    I=2*at/E1; A3=2*(1/s0-at/E1)/E2; A1=(at/E1-s0/(s0*s0+E2))/E2
    return a*a*cc*np.array([I,A1,A3])
def ell(w,Z):
    if w*w/a**2+Z*Z/cc**2<=1: return 0.
    b=a*a+cc*cc-w*w-Z*Z; c_=a*a*cc*cc-w*w*cc*cc-Z*Z*a*a; return (-b+np.sqrt(b*b-4*c_))/2
def dPhi(w,Z): _,A1,A3=ints(ell(w,Z)); return 2*np.pi*A1*w,2*np.pi*A3*Z
_,A1,A3=ints(0.); print("     A1*2+A3 =",2*A1+A3,"(must be 2)")
O2=2*np.pi*(A1-A3*cc**2/a**2)
V=lambda w,Z:Z*dPhi(w,Z)[0]-w*dPhi(w,Z)[1]      # v=(y/w)V
cut=lambda r:1. if r<1.2 else (0. if r>2 else (1+np.cos(np.pi*(r-1.2)/.8))/2)
dcut=lambda r:0. if r<1.2 or r>2 else -np.pi/1.6*np.sin(np.pi*(r-1.2)/.8)
# f=y z cut(r); int grad v.grad f dx = -int v Lap f + 0 ; Lap f = yz(cut''+6cut'/r); weak form in shell only
ddc=lambda r:0. if r<1.2 or r>2 else -(np.pi/.8)**2/2*np.cos(np.pi*(r-1.2)/.8)
gx,gw=np.polynomial.legendre.leggauss(80)
lhs=0.
for u1,w1 in zip(gx,gw):
    for u2,w2 in zip(gx,gw):
        r=1.6+.4*u1; th=np.pi/4*(1+u2); w,Z=r*np.sin(th),r*np.cos(th)
        lhs-=w1*w2*.4*np.pi/4*r*r*np.sin(th)*2*2*np.pi*(w/2*V(w,Z))*Z*(ddc(r)+6*dcut(r)/r)*1.0
Zc=lambda w:cc*np.sqrt(max(0,1-w*w)); mhz=lambda w,Z:2*np.pi*A3*Z
sf=lambda F:quad(lambda s:F(np.sin(s))*np.cos(s),0,np.pi/2,limit=200)[0]
Tv=8*np.pi*sf(lambda w:2*np.pi*w*(w/2)*V(w,Zc(w))*Zc(w)/mhz(w,Zc(w)))
Ts=8*np.pi*sf(lambda w:2*np.pi*w*(w*w/2)*O2*Zc(w)**2/mhz(w,Zc(w)))
rep("(D5.4) Maclaurin, e=0",(lhs-Tv+Ts)/Ts,(lhs-Tv+1.05*Ts)/Ts,2e-5,1e-2)
# slow rotation limit
def ratio(c):
    global cc; cc=c; _,A1,A3=ints(0.); O=np.sqrt(2*np.pi*(A1-A3*c*c)); M=4*np.pi/3*c
    return M*M*(1-c*c)/5/(.4*M*O)**2*M/1.0
rep("nearly spherical limit 25/8",ratio(.999)-25/8,ratio(.8)-25/8,1e-2,1e-1); cc=.8

# ---------- 7. test function: n=1 polytrope, radius 1, phi=f(r)yz, f(2)=1, f>=1
s=solve_ivp(lambda r,Y:[Y[1],-6*Y[1]/r-(np.pi**2 if r<1 else 0)*Y[0]],(1e-6,2),[1,0],rtol=1e-10,atol=1e-12,max_step=.01)
F=s.y[0]/s.y[0][-1]; b=F.min()>=1-1e-9; ok&=b; print("PASS" if b else "FAIL",f"phi>=yz: min f={F.min():.6f}, f(0)={F[0]:.4f}")
s=solve_ivp(lambda r,Y:[Y[1],-6*Y[1]/r-(9*np.pi**2 if r<1 else 0)*Y[0]],(1e-6,2),[1,0],rtol=1e-10,atol=1e-12,max_step=.01)
F=s.y[0]/s.y[0][-1]; print("     control, potential not of the form rho'(h) of a star: min f=%.3f (must be <1)"%F.min()); ok&=F.min()<1
print("PART 2", "ALL PASS" if ok else "SOME FAILED")
print("ALL PASS" if ok and part1 else "SOME FAILED")
