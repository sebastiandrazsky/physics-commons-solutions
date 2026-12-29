# Slice m=b=0 = Pomeransky-Sen'kov rings (hep-th/0612005, eqs (1)-(3)) (Section 6.2): exact identities in (x,y,e,f), alpha=e^2, beta=f^2, nu=alpha beta, lambda=alpha+beta
from exact import *
M0={k:[e for e in T if e[3]==0] for k,T in polys(('X','Npp','Nss','Nps','Ntp','Nts','at','ap','as','ntt')).items()}   # part m=0
K=Field(['x','y','e','f']); x,y,e,f=K.gens; one=K.one
al,be=e*e,f*f; nu,la=al*be,al+be; r=(1+al)*(1-be)/((1-al)*(1+be)); k=4*(al-be)**2/((1-al*al)*(1-be*be)); w=k+4; q=(f/e)*(1-al*al)/(2*(al-be))
a2=q*q*k; check('w=(r+1)^2/r and q^2 k = beta(1-alpha^2)/(alpha(1-beta^2))',w==(r+1)**2/r and a2==be*(1-al*al)/(al*(1-be*be)))
PmQ=-1*(1-al)*(1+be)/(1+al); PpQ=-1*(1+al)*(1-be)/(1-al); P0,Q0=(PmQ+PpQ)/2,(PpQ-PmQ)/2
U=lambda z:(P0+Q0*z)/(1+be*z); u,v=U(x),U(y); check('Moebius map: x=1,-1,-1/alpha,-1/beta -> x3,x1,x2=1,oo',(P0-Q0/al)/(1-be/al)==one and P0+Q0==-1*r*(1+be) and P0-Q0==-1*(1-be)/r)
def ours():
    un,ud,vn,vd,wn,wd,qn,qd=u.n,u.d,v.n,v.d,w.n,w.d,q.n,q.d; out={}
    for k_,T in M0.items():
        T=[t for t in T if t[5]==0 and t[6]==0]
        if not T: out[k_]=K.R(0*K._1); continue
        A,B,C,D=[max(t[i] for t in T) for i in (0,1,2,4)]; s=0*K._1
        pw=lambda p,n:[p**i for i in range(n+1)]
        a1,a2_,b1,b2,c1,c2,d1,d2=pw(un,A),pw(ud,A),pw(vn,B),pw(vd,B),pw(wn,C),pw(wd,C),pw(qn,D),pw(qd,D); g={}
        for t in T: g.setdefault((t[2],t[4]),[]).append(t)
        for (i2,i4),L in g.items():
            z=0*K._1
            for t in L: z=z+t[7]*a1[t[0]]*a2_[A-t[0]]*b1[t[1]]*b2[B-t[1]]
            s=s+z*c1[i2]*c2[C-i2]*d1[i4]*d2[D-i4]
        out[k_]=K.R(s,a2_[A]*b2[B]*c2[C]*d2[D])
    return out
O=ours()
G=lambda z:(1-z*z)*(1+la*z+nu*z*z); sn=e*f
H=lambda x,y:1+la*la-nu*nu+2*la*nu*(1-x*x)*y+2*x*la*(1-y*y*nu*nu)+x*x*y*y*nu*(1-la*la-nu*nu)
J=2*(1-x*x)*(1-y*y)*la*sn/((x-y)*(1-nu)**2)*(1+la*la-nu*nu+2*(x+y)*la*nu-x*y*nu*(1-la*la-nu*nu))          # /k^2
F=lambda x,y:2/((x-y)**2*(1-nu)**2)*(G(x)*(1-y*y)*(((1-nu)**2-la*la)*(1+nu)+y*la*(1-la*la+2*nu-3*nu*nu))+G(y)*(2*la*la+x*la*((1-nu)**2+la*la)+x*x*((1-nu)**2-la*la)*(1+nu)+x**3*la*(1-la*la-3*nu*nu+2*nu**3)-x**4*(1-nu)*nu*(-1+la*la+nu*nu)))
Hx,Hy=H(x,y),H(y,x); Fx,Fy=F(x,y),F(y,x); const=lambda z: free(z,0) and free(z,1)
Wpsi=(1-x*x)*y*sn; Wphi=(1+y)/(1-la+nu)*(1+la-nu+x*x*y*nu*(1-la-nu)+2*nu*x*(1-y))      # Omega = -2 k la sqrt((1+nu)^2-la^2)/Hy (Wpsi dpsi+Wphi dphi)
g1=lambda z:(z*z+(w-2)*z+1)*(1-z); gg=g1(u)*g1(v); X=O['X']
check('gauge field zero',O['at']==0 and O['ap']==0 and O['as']==0)
fac=((1+be*x)*(1+be*y))**2; c2=X/(-1*w*w)*fac/Hx; check('(C) conformal factor',const(c2))
pf=q*k; ps=1-a2; t1=-1*q*k; t2=r-a2/r; De=pf*pf-ps*ps; p_=formulas('par',dict(w=w,m=0*one,q=q,b=0*one),one); ta=formulas('tau',dict(p_,r=r),one); check('tau1,tau2,p_phi,p_psi',ta['tau1']==t1 and ta['tau2']==t2 and p_['pph']==pf and p_['pps']==ps)
f1=(pf/De,ps/De); f2=(-1*ps/De,-1*pf/De)
Np=lambda a,b_:a[0]*b_[0]*O['Npp']+(a[0]*b_[1]+a[1]*b_[0])*O['Nps']+a[1]*b_[1]*O['Nss']
N11,N12,N22=Np(f1,f1),Np(f1,f2),Np(f2,f2); Nt=lambda z:z[0]*O['Ntp']+z[1]*O['Nts']; NT1,NT2=Nt(f1)-t1*N11-t2*N12,Nt(f2)-t1*N12-t2*N22
D2=(x-y)**2; c1=N22*fac*fac/(D2*Fy); z=N12*fac*fac/(c1*D2*J); check('(A) inverse angular block (three components, one orientation sign)',const(c1) and N11*fac*fac==-1*c1*D2*Fx and (z==one or z==-1*one))
cB=(N11*N22-N12*N12)/(gg*Hx*Hy)*fac*fac; check('(B) determinant',const(cB)); sg=1 if z==one else -1
r1=N11*Wpsi+N12*Wphi*sg; r2=N12*Wpsi+N22*Wphi*sg; z1=NT1/r1*Hy; check('(D) rotation one-form',const(z1) and z1==NT2/r2*Hy)
lam2=4*r**3/((r*r-1)**2*(1+r)**2); check('g_TT',cB*De*De==-1*w**4*c2*c2)
J1=Q0-P0*be; rG=g1(u)*(1+be*x)**4/G(x); check('g(u)(1+beta x)^4 = const G(x)',const(rG))
K2=c2*(1/(J1*J1))*(-1*J1*J1/rG)*(1-nu)**2/2; check("L'^2 = 16 alpha^2 k_PS^2/(1-alpha^2)^2",K2*16*al*al==(1-al*al)**2)
check('scale of the angles (period 2 pi)',K2==-1*w*w*c2*c1*lam2/(J1*J1*cB)); check('scale of the time coordinate',lam2*z1*z1==K2*4*la*la*((1+nu)**2-la*la))
finish('special_ps')
