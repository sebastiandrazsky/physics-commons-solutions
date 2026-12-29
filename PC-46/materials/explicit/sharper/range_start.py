# COMPUTED (ball arithmetic). The start state Xi^ = Xi_0 + sum_{1<=k<=q} mu^k Xi^(k) (polynomials in rho, T) and its residual for a/M=1.
# usage: range_start.py q I D name     (accepted run: 9 5 54 start9)
# Output: name.json, upper bounds of the norms of all atoms and of the residual, order by order in mu, harmonic by harmonic;
#         name_coefficients.json, the coefficients of the polynomials themselves, exact dyadic numbers m*2^e written as "m e".
# An element is, for every order n in mu, a Laurent polynomial in T with polynomial coefficients in rho (balls), plus rem[n],
# a bound for the norm W of the omitted part, W(rho^k T^i)=rho_1^k ZW^|i|. Every operation below keeps "true element in polynomial + rem".
import sys,os,json
import numpy as np
from fractions import Fraction as Q
from math import factorial
import range_prof                             # loads prof with 700 bits
from range_prof import prof,arb,A
from flint import arb_poly,ctx
import rows
ctx.prec=int(os.environ.get('PREC','330'))
Z0=arb(0); O1=arb(1)
def up(x): return x.abs_upper()
R1=A("1.1")
def q2a(x): return arb(x.numerator)/x.denominator if isinstance(x,Q) else (x if isinstance(x,arb) else arb(x))
def zeros(*s): a=np.empty(s,dtype=object); a.fill(Z0); return a
class Dom:
    def __init__(s,NM,I,D,ZW):
        s.NM,s.I,s.D,s.ZW=NM,I,D,A(ZW); s.st=2*D-1; s.w=[[up(R1**k*s.ZW**abs(i)) for k in range(D)] for i in range(-I,I+1)]
        s.wt=[up(s.ZW**i) for i in range(4*I+2)]; s.wr=[up(R1**k) for k in range(2*D)]
    def zero(s): return Ser(s,[None]*s.NM)
    def mono(s,c=1,n=0,i=0,k=0):
        z=s.zero()
        if n<s.NM and k<s.D: a=zeros(2*s.I+1,s.D); a[i+s.I,k]=q2a(c); z.a[n]=a
        return z
class IW: pass
class Ser:
    def __init__(s,d,a,rem=None): s.d=d; s.a=a; s.rem=rem or [Z0]*d.NM; s._p={}; s._w={}
    def poly(s,n):
        if n not in s._p:
            d=s.d; L=[]; pad=[0]*(d.st-d.D)
            for r in s.a[n]: L+=list(r)+pad
            s._p[n]=arb_poly(L)
        return s._p[n]
    def nrm(s,n):
        if n not in s._w:
            t=Z0
            if s.a[n] is not None:
                for r,w in zip(s.a[n],s.d.w):
                    for x,y in zip(r,w):
                        if x is not Z0: t=t+abs(x)*y
            s._w[n]=up(t)
        return s._w[n]
    def __add__(s,o):
        if not isinstance(o,Ser): o=s.d.mono(o)
        return Ser(s.d,[y if x is None else (x if y is None else x+y) for x,y in zip(s.a,o.a)],[x+y for x,y in zip(s.rem,o.rem)])
    __radd__=__add__
    def __neg__(s): return Ser(s.d,[None if x is None else -x for x in s.a],s.rem)
    def __sub__(s,o): return s+(-o)
    def __rsub__(s,o): return (-s)+o
    def scale(s,c): c=q2a(c); return Ser(s.d,[None if x is None else x*c for x in s.a],[up(r*c) for r in s.rem])
    def __mul__(s,o):
        d=s.d; I,D=d.I,d.D
        if isinstance(o,IW):
            z=[]
            for x in s.a:
                if x is None: z.append(None); continue
                b=zeros(2*I+1,D)
                for i in range(2*I,0,-1): b[i-1]=b[i]-x[i]
                assert all((b[0]-x[0])[k].contains(0) for k in range(D)); z.append(b)
            assert all(r==0 for r in s.rem); return Ser(d,z)
        if not isinstance(o,Ser): return s.scale(o)
        a=[]; rem=[]; na=[n for n in range(d.NM) if s.a[n] is not None]; nb=[n for n in range(d.NM) if o.a[n] is not None]
        for n in range(d.NM):
            C=None; r=Z0
            for p in range(n+1):
                q=n-p; ra,rb=s.rem[p],o.rem[q]
                if ra!=0: r=r+ra*((o.nrm(q) if o.a[q] is not None else Z0)+rb)
                if rb!=0 and s.a[p] is not None: r=r+rb*s.nrm(p)
                if s.a[p] is None or o.a[q] is None: continue
                X=s.poly(p)*o.poly(q); C=X if C is None else C+X
            if C is None: a.append(None); rem.append(up(r)); continue
            c=C.coeffs(); c=c+[Z0]*((4*I+1)*d.st-len(c)); z=zeros(2*I+1,D); any_=False; drop=Z0
            for i in range(4*I+1):
                row=c[i*d.st:(i+1)*d.st]
                if I<=i<=3*I:
                    z[i-I]=row[:D]
                    if D>1:
                        for k in range(D,d.st):
                            if row[k]!=0: drop=drop+abs(row[k])*d.wr[k]*d.wt[abs(i-2*I)]
                else:
                    for k,x in enumerate(row):
                        if x!=0: drop=drop+abs(x)*d.wr[k]*d.wt[abs(i-2*I)]
            a.append(z); rem.append(up(r+drop))
        return Ser(d,a,rem)
    def __rmul__(s,o): return s*o
    def __pow__(s,k):
        r=s
        for _ in range(k-1): r=r*s
        return r
    def sh(s,k):
        for n in range(k): assert (s.a[n] is None or all(x.contains(0) and up(x)<A("1e-60") for r in s.a[n] for x in r)) and s.rem[n]<A("1e-30"),(n,k)   # Lemma 2.1: these orders vanish exactly
        return Ser(s.d,s.a[k:]+[None]*k,s.rem[k:]+[Z0]*k)
class Ops:
    def __init__(s,d): s.d=d
    def c(s,x): return s.d.mono(x)
    def _ser(s,z,co):       # sum co(k) z^k, z=O(mu)
        d=s.d
        if z.a[0] is not None: assert all(x.contains(0) and up(x)<A("1e-60") for r in z.a[0] for x in r)
        assert z.rem[0]==0
        z=Ser(d,[None]+z.a[1:],z.rem); f=[n for n in range(d.NM) if z.a[n] is not None or z.rem[n]!=0]; r=s.d.mono(co(0))
        if not f: return r
        p=z;k=1
        while k*f[0]<d.NM:
            r=r+p.scale(co(k)); k+=1
            if k*f[0]<d.NM: p=p*z
        return r
    def exp(s,x): return s._ser(x,lambda k:Q(1,factorial(k)))
    def inv(s,x): return s._ser(x-1,lambda k:Q((-1)**k))
    def ln(s,x): return s._ser(x-1,lambda k:Q((-1)**(k+1),k) if k else Q(0))
    def sqrt(s,x):
        def b(k):
            r=Q(1)
            for i in range(k): r*=(Q(1,2)-i)/(i+1)
            return r
        return s._ser(x-1,b)
class Star:
    def __init__(s,q,I,D,ZW,j=1):
        s.q,s.I,s.D,s.j=q,I,D,Q(j); NM=q+7; s.NM=NM; s.d=Dom(NM,I,D,ZW); s.ds=Dom(NM,I,1,ZW)
        s.lam,s.t=+prof.lam,+prof.t; lam=s.lam; J=q2a(s.j); s.A=5*J/(2*lam); G=[+x for x in prof.g[:D]]; s.G=G
        z=lambda:zeros(NM,I+1,D); s.chi,s.al,s.bs,s.k,s.v=z(),z(),z(),z(),z()
        s.E,s.B,s.H,s.X=[zeros(NM,I+1) for _ in range(4)]; s.Hs=zeros(NM,2*I+1); s.tau=zeros(NM); d=s.d
        s.y=d.mono(Q(-1,4),0,1,2)+d.mono(Q(1,2),0,0,1)+d.mono(Q(-1,4),0,-1,0); s.ys=s.ds.mono(Q(-1,4),0,1)+s.ds.mono(Q(1,2))+s.ds.mono(Q(-1,4),0,-1)
        AA=s.A; s.chi[0,0]=np.array([AA*x for x in G],dtype=object); a=np.array([-12*AA/lam*x for x in G],dtype=object); a[0]+=-A("1.2")*lam*AA-2*J; a[1]+=A("1.2")*lam*AA; s.al[0,0]=a
        s.X0=(AA*AA*(144*lam**2/175-16)).sqrt(); s.X[0,0]=s.X0; h3=(s.X0**2-3*J*J)/4; s.H[0,1]=h3
        s.H[0,0]=h3/3-(10*J*J-A(27)/15-A(117)/25+A(181)/70+A("0.5"))/3
        s.REM0=A("1e-60"); K=sum((abs(x)*A(k+1)**3*R1**k for k,x in enumerate(prof.g) if k>=D-3),Z0)*A("1e4")*(AA+1)**2*s.d.ZW; assert K<s.REM0,("tail of G",K)
        # tail of G (degrees >=D-3, with margin for V, Vbar, flat, v_0 and the factor y): below REM0. prof.tail bounds the degrees >=70
        chi0=s.full(s.chi[:1]); s.s0p=[d.mono(1)]; s0=s.y*chi0; s.cs0p=[chi0]
        for m in range(I): s.s0p.append(s.s0p[-1]*s0); s.cs0p.append(s.cs0p[-1]*s0)
        src=s0.scale(12*lam*lam*AA)+d.mono(A("-5.4"))+d.mono(A("-23.4"),0,0,1)+d.mono(A("18.1"),0,0,2)
        f=zeros(1,I+1); f[0,0]=A(2)/3-J*J/2+A("0.75")*J*J; f[0,1]=A("1.5")*J*J/4; s.f0=f[0]
        s.v[0:1]=s.lap(A("0.5"),s.sig(src.a[0][None]),f); s.tau[0]=2*s.at1(s.uS()[0])
    def at1(s,c): return c[0]+2*sum(c[1:],Z0)
    def full(s,g):
        z=s.d.zero(); I,D=s.I,s.D
        for n in range(g.shape[0]):
            a=None
            for m in range(I+1):
                if all(x is Z0 or x==0 for x in g[n,m]): continue
                if a is None: a=zeros(2*I+1,D)
                assert all(x==0 for x in g[n,m,max(0,D-2*m):]) or n==0,(n,m)
                if 2*m<D: a[I+m,2*m:]+=g[n,m,:D-2*m]
                if m: a[I-m]+=g[n,m]
            z.a[n]=a
        return z
    def sig(s,a):
        z=zeros(a.shape[0],s.I+1,s.D)
        for m in range(s.I+1):
            if 2*m<s.D: z[:,m,:s.D-2*m]=a[:,s.I+m,2*m:]
        return z
    def rad(s,q,m,nu,la,f):
        D=s.D; p=zeros(D); h=zeros(D); h[0]=O1
        for k in range(D-1):
            c=1/(4*(k+1)*(k+2*m+1+nu)); p[k+1]=(q[k]-la*p[k])*c; h[k+1]=-la*h[k]*c
        return p+h*((f-sum(p,Z0))/sum(h,Z0))
    def lap(s,nu,sg,f,la=Z0):
        g=zeros(*sg.shape)
        for m in range(s.I,-1,-1): g[0,m]=s.rad(sg[0,m]+s.coup(g,m,nu)[0],m,nu,la,f[0,m])
        return g
    def coup(s,g,m,nu):
        q=zeros(g.shape[0],s.D)
        for k in range(m+1,s.I+1):
            w=k-1-m
            if w<s.D and g.shape[0]: q[:,w:]+=g[:,k,:s.D-w]*(8*nu*k)
        return q
    def lapl(s,nu,g):    # sigma_m of Lap_n F, formula (4.4)
        z=zeros(*g.shape); kk=np.array([4*k*(A(k)+0) for k in range(s.D)],dtype=object)
        for m in range(s.I+1):
            c=np.array([4*k*(k-1+2*m+1+nu) for k in range(s.D)],dtype=object); z[:,m,:-1]=(g[:,m]*c)[:,1:]; z[:,m]-=s.coup(g,m,nu)
        return z
    def der(s,g): return (g*np.arange(s.D)).sum(-1)
    def uS(s):
        c=s.v.sum(-1)+s.H*A("0.5"); c[:,0]=c[:,0]+s.H[:,0]*A("0.5"); return c
    def fields(s):
        d=s.d; I=s.I; n21=np.array([2*m+1 for m in range(I+1)],dtype=object); gb=s.bs.copy(); gu=s.v.copy(); gk=s.k.copy(); hf=s.H*A("0.5"); hf[:,0]=s.H[:,0]
        gu[:,:,1]=gu[:,:,1]+hf; gk[:,:,0]=gk[:,:,0]+hf*n21
        for m in range(I+1):
            for i in range(m+1): gb[:,m-i,i]=gb[:,m-i,i]+s.H[:,m]
        s.g=dict(chi=s.chi,al=s.al,b=gb,kap=gk,u=gu); r={k:s.full(x) for k,x in s.g.items()}
        for k in('chi','al','u'): r[k].rem[0]=s.REM0
        return r
    def flat(s,g):
        I,D=s.I,s.D; dd=zeros(*g.shape); dd[...,:-1]=(g*np.arange(D))[...,1:]; z=s.full(dd).scale(2)
        for n in range(g.shape[0]):
            for m in range(1,I+1):
                if all(x is Z0 or x==0 for x in g[n,m]): continue
                if z.a[n] is None: z.a[n]=zeros(2*I+1,D)
                for i in range(2*m-1):
                    w=2*m-2-i
                    z.a[n][I+m-1-i,w:]-=g[n,m,:D-w]*(4*m)
        return z
    def rdiv(s,F):
        a=[]
        for x in F.a:
            if x is None: a.append(None); continue
            z=zeros(*x.shape); z[:,:-1]=x[:,1:]; assert all(u.contains(0) or F.rem[0]!=0 for u in x[:,0]); a.append(z)
        return Ser(s.d,a,F.rem)
    def VV(s,F):
        I,D=s.I,s.D; i=np.arange(-I,I+1)[:,None]; k=np.arange(D)[None,:]; V=(k-2*i).astype(object); W=(k+0*i).astype(object)
        return Ser(s.d,[None if x is None else x*V for x in F.a],F.rem),Ser(s.d,[None if x is None else x*W for x in F.a],F.rem)
    def interior(s,which=(0,1,2,3,4)):
        d=s.d; O=Ops(d); a=s.fields(); a['e']=d.mono(1,2); a['rho']=d.mono(1,0,0,1); a['y']=s.y; I,D=s.I,s.D
        def mu(c):
            z=d.zero()
            for n in range(d.NM):
                if not (c[n] is Z0 or c[n]==0): b=zeros(2*I+1,D); b[I,0]=c[n]; z.a[n]=b
            return z
        a['tau']=mu(s.tau); S=s.y*a['chi']; P=[d.mono(1),S]
        nzc=lambda c:not all(x is Z0 or x==0 for x in c)
        K=max([k for k in range(I+1) if nzc(s.E[:,k]) or nzc(s.B[:,k])]+[0])
        def lc(c):
            z=d.zero()
            for k in range(c.shape[1]):
                if nzc(c[:,k]):
                    while len(P)<=k: P.append(P[-1]*S)
                    z=z+P[k]*mu(c[:,k])
            return z
        kk=np.arange(I+1).astype(object); lam,AA=s.lam,s.A; iv=lambda h:np.array([1/A(k+h) for k in range(I+1)],dtype=object)
        a['L1']=lc(s.E)+lam; a['Lp']=lc(s.E*(kk+1))+lam; a['I2']=lc(s.E*iv(2))+lam/2; a['Bp']=lc(s.B)+lam*lam*AA
        Bc=zeros(d.NM,K+2); Bc[:,1:]=(s.B*iv(1))[:,:K+1]; Bc[0,1]=Bc[0,1]+lam*lam*AA; a['B']=lc(Bc)
        e=a['e']; that=O.exp(-(e*2))*(1+e*e*e*a['tau']); ti=O.inv(that); r=O.sqrt(that)*ti; J=d.zero(); pc=Bc; co=Q(1); q=1; e4=e**4
        while 4*(q-1)<d.NM:
            top=max([k for k in range(pc.shape[1]) if nzc(pc[:max(1,d.NM-4*(q-1)),k])]+[0]); c=zeros(d.NM,top+1); c[:]=pc[:,:top+1]
            J=J+(r*lc(c*np.array([1/A(k+1) for k in range(top+1)],dtype=object))).scale(co); nw=zeros(d.NM,top+1+Bc.shape[1])
            for n1 in range(d.NM):
                for n2 in range(d.NM-n1):
                    for k1 in range(top+1):
                        if c[n1,k1] is Z0 or c[n1,k1]==0: continue
                        for k2 in range(Bc.shape[1]):
                            if not(Bc[n2,k2] is Z0): nw[n1+n2,k1+k2]=nw[n1+n2,k1+k2]+c[n1,k1]*Bc[n2,k2]
            pc=nw; co*=2*(Q(1,2)-q)/(q+1); r=r*ti*e4; q+=1
        a['J1']=J; vv={k:s.VV(a[k]) for k in('chi','al','b','u')}; fl={k:s.flat(s.g[k]) for k in vv}
        for k in('chi','al','u'): fl[k].rem[0]=s.REM0
        gc={}
        def gr(f,g):
            if (f,g) not in gc: gc[f,g]=s.rdiv(vv[f][0]*vv[g][1]+vv[f][1]*vv[g][0]).scale(2)
            return gc[f,g]
        a['gr']=gr; a['fl']=lambda f:fl[f]; a['rd']=lambda f:vv[f][0]+vv[f][1]
        s.args=a; return [G.sh(2*k) for G,k in zip(rows.interior(O,a),rows.KI)]
    def symS(s,c):
        z=s.ds.zero(); I=s.I
        for n in range(c.shape[0]):
            b=zeros(2*I+1,1)
            for m in range(I+1): b[I+m,0]=c[n,m]; b[I-m,0]=c[n,m]
            z.a[n]=b
        return z
    def surface(s):
        d=s.ds; O=Ops(d); I=s.I; a=dict(e=d.mono(1,2),T=d.mono(1,0,1),Ti=d.mono(1,0,-1),iw=IW(),y=s.ys); n21=np.array([2*m+1 for m in range(I+1)],dtype=object)
        def one(c,o):
            z=d.zero()
            for n in range(d.NM):
                b=zeros(2*I+1,1)
                for m in range(I+1): b[I+o*m,0]=c[n,m]
                z.a[n]=b
            return z
        a['H1']=one(s.H,-1); a['H2']=one(s.H,1); a['dh']=one(s.H*n21,-1); a['dhb']=one(s.H*n21,1)
        a['Hs']=Ser(d,[x[:,None] for x in s.Hs]); a['Hs2']=Ser(d,[x[::-1][:,None] for x in s.Hs]); a['Bs']=s.symS(s.der(s.bs)); al=s.al.sum(-1); al[0,0]=-2*q2a(s.j); u=s.uS()
        u[0]=s.f0+s.H[0]*A("0.5"); u[0,0]=u[0,0]+s.H[0,0]*A("0.5"); a['u']=s.symS(u); a['al']=s.symS(al); a['X']=s.symS(s.X)
        kp=s.H*n21*A("0.5"); kp[:,0]=s.H[:,0]; kp=kp+s.k.sum(-1); a['kap']=s.symS(kp)
        t=zeros(d.NM,I+1); t[:,0]=s.tau; z=d.zero()
        for n in range(d.NM): b=zeros(2*I+1,1); b[I,0]=s.tau[n]; z.a[n]=b
        a['tau']=z; s.uSv,s.alS,s.kpS=u,al,kp
        return [G.sh(2*k) for G,k in zip(rows.surface(O,a,s.j),rows.KS)]
    def solve(s,g1,g2,g3,g4,g5,b1,a0,a1,k0,v0,v1,t0):
        I,D,lam,AA=s.I,s.D,s.lam,s.A; z=lambda:zeros(1,I+1,D); chi,al=z(),z(); E,B=zeros(1,I+1),zeros(1,I+1); q1,q2=g1.copy(),g2.copy(); h15=A("1.5"); mx=s.mx
        for m in range(mx,-1,-1):
            c1=s.rad(q1[0,m]+s.coup(chi,m,h15)[0],m,h15,lam**2,Z0); sa=s.sig(s.cs0p[m].a[0][None])[0]; sb=s.sig(s.s0p[m].a[0][None])[0]
            xa=s.rad(sa[m]*(-lam*(m+2)),m,h15,lam**2,Z0); xb=s.rad(sb[m],m,h15,lam**2,Z0)
            c2=s.rad(q2[0,m]+s.coup(al,m,h15)[0]+c1*(12*lam),m,h15,Z0,a0[0,m]); ya=s.rad(xa*(12*lam)+sa[m]*12,m,h15,Z0,Z0); yb=s.rad(xb*(12*lam),m,h15,Z0,Z0)
            a11,a12,a21,a22=s.der(xa),s.der(xb),s.der(ya),s.der(yb); r1,r2=b1[0,m]-s.der(c1),a1[0,m]-s.der(c2); dt=a11*a22-a12*a21
            ee,bb=((r1*a22-r2*a12)/dt).mid(),((a11*r2-a21*r1)/dt).mid(); E[0,m],B[0,m]=ee,bb
            chi[0,m]=c1+xa*ee+xb*bb; al[0,m]=c2+ya*ee+yb*bb
            for i in range(m): q1[0,i]+=sa[i]*(-lam*(m+2)*ee)+sb[i]*bb; q2[0,i]+=sa[i]*(12*ee)
        bs=s.lap(O1,g3,zeros(1,I+1)); Bs=s.der(bs)[0]
        sh=lambda c,o:np.array([c[abs(m+o)] if abs(m+o)<=I else Z0 for m in range(I+1)],dtype=object)
        y2=(sh(Bs,-1)-Bs*2+sh(Bs,1))*A("-0.5"); k=s.lap(Z0,g4*A("0.5"),k0+y2); Hs=s.Hsof(Bs); Hp=Hs[I:]; Hm=Hs[I::-1]
        F=s.y*s.full(chi); src=g5+k*6+s.sig(F.a[0][None])*(12*lam*lam*AA) if F.a[0] is not None else g5+k*6
        for m in range(I):
            if not(B[0,m] is Z0): src=src+s.sig(s.s0p[m+1].a[0][None])*(12*B[0,m]/(m+1))
        src=src-bs*2*np.arange(D)-bs*(2*np.arange(I+1)[None,:,None]); v=s.lap(A("0.5"),src,v0+(Hp+Hm)*A("0.5")); Vv=s.der(v)[0]
        H=(v1[0]+(Bs-sh(Bs,-1))*A("0.5")-Hp*A("0.75")-Hm*A("0.25")-Vv)*(A(4)/3); H[0]=H[0]/2
        uS=v.sum(-1)[0]+H*A("0.5"); uS[0]=uS[0]+H[0]*A("0.5"); rhs=t0[0]+uS*2; tau=s.at1(rhs); qq=-rhs; qq[0]=qq[0]+tau; qq=qq/(2*s.X0); X=zeros(I+2)
        for m in range(I,0,-1): X[m-1]=-4*qq[m]+2*X[m]-X[m+1]
        return dict(chi=chi[0],al=al[0],bs=bs[0],k=k[0],v=v[0],E=E[0],B=B[0],H=H,X=X[:I+1],tau=tau)
    def Hsof(s,Bs):     # (2.1), exactly
        I=s.I; Hs=zeros(2*I+1); f=lambda i:Bs[abs(i)] if abs(i)<=I else Z0
        for i in range(-I,I+1): Hs[i+I]=(f(i)-f(i-1))/(1-2*i)
        assert Bs[I]==0; return Hs
    def step(s,n):
        I=s.I; G=s.interior(); S=s.surface(); z=zeros(1,I+1,s.D); s.mx=min(I-1,1+n//4)
        g=[-s.sig(x.a[n][None]) if x.a[n] is not None else z for x in G]; p=lambda i:np.array([S[i].a[n][I:,0]],dtype=object) if S[i].a[n] is not None else zeros(1,I+1)
        d=s.solve(*g,np.array([s.X[n-1]*A("0.5")],dtype=object),p(0),p(1),p(4),p(2),p(3),-p(5))
        md=np.vectorize(lambda x:x.mid() if isinstance(x,arb) else Z0,otypes=[object])
        for k in('chi','al','bs','k','v','E','B','H','X'):
            x=md(d[k]); x[s.mx+1:]=Z0
            if x.ndim==2: x[:,s.D-2*s.mx-4:]=Z0           # a polynomial, exact dyadic coefficients
            if k in('chi','bs'):                          # chi=b*=0 on S exactly: the constant coefficient is minus the sum of the others
                for m in range(s.mx+1): x[m,0]=-sum(x[m,1:],Z0)
            getattr(s,k)[n]=x
        s.tau[n]=d['tau'].mid(); s.Hs[n]=s.Hsof(s.der(s.bs[n:n+1])[0])
    def residual(s):     # norm W of all rows, orders 0..q (order 0 is 0 by Lemma 2.2)
        G=s.interior(); S=s.surface(); I=s.I; nus=[A("1.5"),A("1.5"),O1,Z0,A("0.5")]; F=[s.chi,s.al,s.bs,s.k,s.v]; f=[1,1,1,2,1]; out=[]; top=[]
        for r in range(5):
            L=s.lapl(nus[r],F[r])*f[r]
            if r==4: L=L   # row (5): Lap_3 u = Lap_3 v + 6 Re h' - r d_r b_H is contained in Lap_3 Re(zb h); added below
            T=s.full(L); T=T+G[r]
            if r==4:
                hf=s.H*A("0.5"); hf[:,0]=s.H[:,0]; u=zeros(s.NM,I+1,s.D); u[:,:,1]=hf; T=T+s.full(s.lapl(nus[4],u))
            out.append([up(T.nrm(n)+T.rem[n]) for n in range(s.q+1)])
        sy=lambda c:s.symS(c); half=A("0.5")
        al=s.al.copy(); u=s.v; Vsym=lambda c:np.array([[c[n,abs(i)]*(1) for i in range(-I,I+1)] for n in range(s.NM)],dtype=object)
        def VS(g,val):     # V F on S: coefficient of T^i: g_|i|'(1)+|i| g_|i|(1) - i g_|i|(1)
            d1=s.der(g); z=s.ds.zero()
            for n in range(s.NM):
                b=zeros(2*I+1,1)
                for i in range(-I,I+1): b[i+I,0]=d1[n,abs(i)]+(abs(i)-i)*val[n,abs(i)]
                z.a[n]=b
            return z
        gu=s.g['u']; R=[VS(s.chi,zeros(s.NM,I+1))]; X=s.symS(s.X).scale(half); mX=Ser(s.ds,[None]+X.a[:-1]); R[0]=R[0]-mX
        R+=[s.symS(s.alS)-S[0],VS(s.al,s.alS)-S[1],s.symS(s.uSv)-S[2],VS(gu,s.uSv)-S[3],s.symS(s.kpS)-S[4],S[5]]
        for T in R: out.append([up(T.nrm(n)) for n in range(s.q+1)])
        return out       # rows (1)-(5),(S1),(S2),(S2'),(S3),(S3'),(S4),(S5)
    def norms(s):    # per order n and harmonic m: sum_k |g_k| k^p rho_1^k (upper bounds, floats rounded up)
        s.fields(); fl=lambda x:float(up(x*(1+A("1e-12"))))*(1+1e-12); w=[R1**k for k in range(s.D)]
        def nb(g,p,m0=0): return [[fl(sum((abs(x)*(A(k)+(m if m0 else 0))**p*w[k] if p else abs(x)*w[k] for k,x in enumerate(g[n,m]) if not(x is Z0)),Z0)) for m in range(s.I+1)] for n in range(s.q+1)]
        o={k:[nb(s.g[k],0),nb(s.g[k],1,1),nb(s.g[k],2,1)] for k in('chi','al','b','u')}; o['kap']=[nb(s.g['kap'],0)]; o['bs']=[nb(s.bs,0)]
        v=lambda c:[[fl(x) for x in c[n]] for n in range(s.q+1)]
        for k,c in dict(E=s.E,B=s.B,H=s.H,X=s.X,Bs=s.der(s.bs),Hs=s.Hs).items(): o[k]=v(c)
        o['tau']=[fl(x) for x in s.tau[:s.q+1]]; o['chi0']=[[x.str(40) for x in s.chi[n,0]] for n in range(1,s.q+1)]; return o
if __name__=="__main__":
    import time
    q,I,D=[int(x) for x in sys.argv[1:4]]; s=Star(q,I,D,"4e11"); t0=time.time()
    for n in range(1,q+1): s.step(n); print("order",n,"%.0fs"%(time.time()-t0),"max m",s.mx,"chi",' '.join('%.3g'%float(sum((abs(x) for x in r),Z0)) for r in s.chi[n]),"| v",' '.join('%.3g'%float(sum((abs(x) for x in r),Z0)) for r in s.v[n]),flush=True)
    R=s.residual(); names=['(1)','(2)','(3)','(4)','(5)','(S1)','(S2)','(S2v)','(S3)','(S3v)','(S4)','(S5)']
    for nme,r in zip(names,R): print("residual",nme,' '.join('%.0e'%float(x) for x in r))
    o=s.norms(); o['res']=[[float(x)*(1+1e-12) for x in r] for r in R]; o['q'],o['I'],o['D'],o['ZW']=q,I,D,4e11; json.dump(o,open(sys.argv[4]+'.json','w'))
    dy=lambda x:'%s %s'%x.mid().man_exp() if x!=0 else '0 0'; row=lambda r:[dy(x) for x in r]
    json.dump({'orders':'1..%d'%q,**{k:[[row(g) for g in getattr(s,k)[n]] for n in range(1,q+1)] for k in('chi','al','bs','k','v')},**{k:[row(getattr(s,k)[n]) for n in range(1,q+1)] for k in('E','B','H','X')},'tau':row(s.tau[1:q+1])},open(sys.argv[4]+'_coefficients.json','w'))
