# Slice m=0 = Suzuki-Tomizawa rings (Section 6.1): exact identities of rational functions in (x,y,nu,lambda,sigma)=(x,y,n,l,s).
# ST() are the functions (39)-(47) of arXiv:2407.18142 with the sign of h_{+-5} corrected (as in arXiv:2611.26287, (B.56)); env ST_PRINTED=1 uses the sign printed in version 3 (control: must FAIL).
from exact import *
M0={k:[e for e in T if e[3]==0] for k,T in polys(('X','Npp','Nss','Nps','Ntp','Nts','at','ap','as','ntt')).items()}   # part m=0
def ST(x,y,n,l,s,one):
    """returns Hx=H(x,y),Hy=H(y,x), J/l^2, F(x,y)/l^2, F(y,x)/l^2, Ops=Omega_psi/(S l), Oph=Omega_phi/(S l), and swapped ones; S^2=(1-n^2)(1-s^6)/(l(1-l)h2)"""
    s3=s*s*s;s6=s3*s3;h1=l*l+(one-l*l)*n*n;h2=l+(one-l)*n*n;h3=(2*one-l)*l+(one-l)*(one-l)*n*n
    h4=l+(one-l)*n;g4=l-(one-l)*n
    sg5=-1 if os.environ.get('ST_PRINTED') else 1; h5=n*(one+s3)+sg5*h2*(one-s3);g5=n*(one+s3)-sg5*h2*(one-s3)   # h_{+-5}: sign of arXiv:2611.26287 (B.56); the sign printed in 2407.18142 (47) is reversed
    h6=n*(one-l)*(one-s3)+l*(one+s3);g6=n*(one-l)*(one-s3)-l*(one+s3)
    a7=l*n*(one+s3)*(one+s3)*h1-(one-l)*n*(one-s3)*(one-s3)*h1*h2;b7=(one-s6)*h3*g4*h4;h7=a7+b7;g7=a7-b7
    G=lambda z:(one-z*z)*(one+n*z); W=(one-l)*l; n2=n*n; o=one
    def H(x,y):
        return (o+y)*(o+y)*((o-x*x)*(o-n)*n2*g4*g4*(2*s6*h1+(o-n)*(o-s6)*g4*g4)+2*(o+n)*h1*((o-n)*g4-(o+x*n)*(g4+n*g6))*((o-n)*g4-(o+x*n)*(g4+n*g6))) \
         +(-o-y)*(2*(o-x*x)*(o-n)*n2*(2*W*(o-n)*(o-n2)*(o-s6)*g4*g4+h1*g5*g5)+(o+x)*(o+x)*n2*(o+n)*(2*(o-n)*(o-s6)*h2*g4*g4+h1*g5*g5)+(o-x)*(o-x)*(o-n)*n2*(o-n2)*(2*W*(o-n)*(o-s6)*g4*g4+h1*g6*g6)) \
         +8*(o-x)*W*(o-n)*(o-n)*n2*(o-n2)*(o-s6)*h2+8*(o+x)*n2*(o-n2)*(o-s6)*h2*h2+2*(o-x*x)*(o-n)*n2*h1*g5*g5
    def J(x,y): return (o-x*x)*(o-y*y)*n*h1*((o+x*n)*(o+y*n)*g5*g6*g7+(o-n2)*h5*h6*h7)/(2*(x-y)*W*(o-s6)*h2)
    def F(x,y):
        Z=W*(o-s6)*h2
        return (-64*Z*n2*(o+y*n)*(o+y*n)*(o-n2)*G(x)-(o-y*y)*(o-n2)*G(x)*h1*h1*h5*h5*h6*h6/Z
          -G(x)*G(y)*(4*(o-n2)*((o-s6)*g4*g4*h4*h4+n*h1*g6*g6)-4*n*h1*g5*g5+y*n*h1*h1*g5*g5*g6*g6/Z)
          +G(y)*(G(x)*x*n*g7*g7+(o-x*x)*(o-n2)*h7*h7)/Z)/(2*(x-y)*(x-y))
    A=n*(o+s3)/(o-s3); B=(o-s3)*h2/(o+s3)
    def Ops(x,y): return (o+y)/H(y,x)*((o-x*x)*n*h1*h4*h5*((o+y*n)*g4*g4-(o+n)*h1)-(o-x)*n*h1*h5*(h1*(A+B)+(o+n)*h3*h4)
          +n*h1*g5*(o+x*n)*(o+y*n)*(o-x)/(o-n2)*(h1*(A-B)-(o-n)*h3*g4)-2*n*(o+x*n)*(o+y*n)*h1*(o+x)*h2*g4*g6-2*(o+x)*n*(o+n)*(o+x*n)*h1*h2*h4*h6)
    def Oph(x,y): return (o+x)/H(y,x)*(8*W*n2*(o+x*n)*(o+y*n)*(o+y*n)*h1*((o-l)*(o-s3)*h2-l*(o+s3))+2*(o+x)*(o+y)*W*n2*(o+n)*(o+y*n)*h1*g4*h5
          +2*(o-y)*n2*(x+y+n+x*y*n)*h1*h1*g6*h6/(o-s6)+2*(o-y)*W*(o-n)*n2*h1*g4*h6*(6*o-2*n2+2*x*(o+n)+y*(3*o+2*n-n2)+x*y*(3*o+n2))
          +(o+x)*(o-y*y)*n2*h1*g4*h6*(n*h1+h2-W*(o-n)*(7*o+n-2*n2)))
    return dict(Hx=H(x,y),Hy=H(y,x),J=J(x,y),Fx=F(x,y),Fy=F(y,x),Ps=Ops(x,y),Ph=Oph(x,y),PsT=Ops(y,x),PhT=Oph(y,x),h1=h1,h2=h2,W=W,s6=s6,s3=s3,hp4=h4,hm4=g4)
def tau(r,q,b,one):    # m=0: tau1,tau2,p_phi,p_psi
    k=(r-one)*(r-one)/r; a2=q*q*k; w=k+4*one; b3=b*b*b
    t1=b3*(one-a2)*(w-2*one)+q*k*(one+b*b)*(b*b-one-b3*b); A=b3*b3; t2=A/r+r-a2*(A*r+one/r)-2*b3*q*k; c=b3
    return t1,t2,c*(one-a2)+q*k,one-a2+q*c*k,k,a2
K=Field(['x','y','n','l','s']); x,y,n,l,s=K.gens; one=K.one
S=ST(x,y,n,l,s,one)
q=(1-n)/(2*n)*S['hm4']/S['hp4']; b=s; c=s**3; w=4/(1-n*n); r=(1+n)/(1-n)
u=-1*(1+n*n+2*n*x)/(1-n*n); v=-1*(1+n*n+2*n*y)/(1-n*n)

def ours_h():
    X_,Y_,n_,l_,s_=[z.n for z in K.gens]; o=K._1; un=-1*(o+n_**2+2*n_*X_); vn=-1*(o+n_**2+2*n_*Y_); d1=o-n_**2; qn=(o-n_)*(l_-(o-l_)*n_); qd=2*n_*(l_+(o-l_)*n_); out={}
    for k_,T in M0.items():
        A=max(e[0]+e[1]+e[2] for e in T); B=max(e[4] for e in T); g={}
        for e in T:
            key=(e[0],e[1],A-e[0]-e[1]-e[2],e[4]); d=g.setdefault(key,{}); h=(0,0,0,0,3*e[5]+e[6]); d[h]=d.get(h,0)+e[7]*4**e[2]
        t=0*o
        for (i,j,a_,q_),D in g.items(): t=t+K.ctx.from_dict(D)*un**i*vn**j*d1**a_*qn**q_*qd**(B-q_)
        out[k_]=K.R(t,d1**A*qd**B)
    return out
O=ours_h(); const=lambda z: free(z,0) and free(z,1)
s2=s*s; Hx,Hy=S['Hx'],S['Hy']; P=(Hx-s2*Hy)/(1-s2)       # = D H(x,y)
c2=O['X']/(-1*w*w)/P; check('(C) conformal factor: P(u,v) = const * D H(x,y)',const(c2))
t1,t2,pf,ps,k,a2=tau(r,q,b,one)
e=formulas('par',dict(w=w,m=0*one,q=q,b=b),one); ta=formulas('tau',dict(e,r=r),one); check('tau1,tau2,p_phi,p_psi at m=0 agree with the printed formulas',ta['tau1']==t1 and ta['tau2']==t2 and e['pph']==pf and e['pps']==ps)
Np=lambda a,b_: a[0]*b_[0]*O['Npp']+(a[0]*b_[1]+a[1]*b_[0])*O['Nps']+a[1]*b_[1]*O['Nss']
De=pf*pf-ps*ps; f1=(pf/De,ps/De); f2=(-1*ps/De,-1*pf/De)     # dual to (pf,-ps),(ps,-pf)
N11,N12,N22=Np(f1,f1),Np(f1,f2),Np(f2,f2); NtE=lambda f:f[0]*O['Ntp']+f[1]*O['Nts']
NT1=(NtE(f1)-t1*N11-t2*N12)/(1-b*b); NT2=(NtE(f2)-t1*N12-t2*N22)/(1-b*b); d2=(x-y)*(x-y)
# phi_ST <-> n1, psi_ST <-> -n2
c1=N11/(d2*S['Fy']); check('(A) inverse angular block = const * ST block (three components)',const(c1) and N22==-1*c1*d2*S['Fx'] and -1*N12==c1*d2*S['J'])
gg=((u*u+(w-2)*u+1)*(1-u))*((v*v+(w-2)*v+1)*(1-v)); cB=(N11*N22-N12*N12)/(gg*Hx*Hy); check('(B) determinant of that block = const * g(u)g(v)H(x,y)H(y,x)',const(cB))
wp=S['Ps']-S['s3']*S['PhT']; wf=S['Ph']-S['s3']*S['PsT']; r1=N11*wf-N12*wp; r2=N12*wf-N22*wp; z1=NT1/r1
check('(D) rotation one-form, both components, same constant',const(z1) and z1*r2==NT2)
A0=O['at']/O['X']; check('(F) A_T',A0==(Hx-Hy)/(Hx-s2*Hy)*s)
A1=(O['at']*t1/(1-b*b)+O['ap']*pf-O['as']*ps)/O['X']; A2=(O['at']*t2/(1-b*b)+O['ap']*ps-O['as']*pf)/O['X']
SP=-1*s*(1-s2)*(Hy*S['Ps']-s*Hx*S['PhT'])/(Hx-s2*Hy); SF=-1*s*(1-s2)*(Hy*S['Ph']-s*Hx*S['PsT'])/(Hx-s2*Hy); f=-1*z1
check('(F) A_phi and A_psi up to constants',const(A1-f*SF) and const(A2+f*SP))
B=-2*n/(1-n*n); lam2=4*r**3/((r*r-1)**2*(1+r)**2); W=l*(1-l); h2=S['h2']; h4=S['hp4']; Lam=h4**4/((1-n)**2*(1-s2)*(1-S['s6'])*W*h2)
check('(G) g_TT',(1-b*b)**2*cB*De*De==-1*w**4*c2*c2); check('(G) scale of the angles (period 2 pi) with the stated L\'^2/l^2',Lam==-1*B*B*cB/(w*w*c2*c1*lam2))
check('(G) scale of the conformal factor',Lam*c2*(1-n*n)**4*h2*W*(1-S['s6'])==one); check('(G) scale of the time coordinate',Lam*lam2*z1*z1==(1-n*n)*(1-S['s6'])/(W*h2)/(1-s2)**3)
finish('special_st')
