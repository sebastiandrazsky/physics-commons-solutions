# The rows of rows.py, rearranged so that the majorants see the cancellations of order e (Lemma 9.1' of sharper_range.md). Built from the text of rows.py by the replacements below.
# Run as a program it checks that both versions agree at random arguments (TEST; the identity itself is proved in Lemma 9.1') and prints classes().
import os,sys
_d=os.path.dirname(os.path.abspath(__file__)); _s=open(os.path.join(_d,'rows.py')).read()
def rep(a,b):
    global _s
    assert _s.count(a)==1,(a,_s.count(a)); _s=_s.replace(a,b)
rep("    WWy=-(c(72)","""    zq=-(O.expm1(-(c(2)*e)-c(2)*U)*(one+e3*tau)+e3*tau+c(2)*e2*B*Fi); zt=e4*F*y*al*al*Ri2       # zq=1-q^2/F, zt=1/F+G^tt
    w3=c(12)*e4*fr*al*sg12*q*y*chi*L1; w4=c(6)*e3*fr*y*chi*chi*L1*L1
    ww6=c(6)*e*sg*(zq+q2*zt)-w3+w4                                                       # ww8+6 e sg
    WWy=-(c(72)""")
rep("G3=e2*(c(6)-c(6)*rho)+m*R*(ww8+c(6)*e*sg)-m*Ri*WWy","G3=e2*(c(6)-c(6)*rho)+m*R*ww6-m*Ri*WWy")
rep("G4=e2*(c(6)-c(8)*rho)-c(2)*mFS+c(Q(1,2))*F*F*om+c(2)*gUU+ps-m*ww8+c(3)*m*Ri2*WWy","G4=e2*(c(6)-c(8)*rho)+O.exp(c(2)*k)*(c(6)*e*sg*Fi*(zq-q2*zt)+c(144)*e4*sg*y*chi*chi*I1*I1*Ri2*Fi*Fi+Fi*(w3-w4))+c(Q(1,2))*F*F*om+c(2)*gUU+ps+c(3)*m*Ri2*WWy")
rep("UK=c(Q(1,2))*(O.ln(N1)-O.ln(N2)); VUK=c(Q(1,2))*(VN1*O.inv(N1)-VN2*O.inv(N2))","iN2=O.inv(N2); dN=c(2)*e*X+c(2)*e2; UK=c(Q(1,2))*O.ln(one-dN*iN2); VUK=c(Q(1,2))*(VN1*dN*O.inv(N1)*iN2-c(2)*e*VX*iN2)")
_g=dict(__name__='rows2_body'); exec(compile(_s,'rows2_body','exec'),_g)
interior,surface,pressure,KI,KS,M,MajOps,Num=[_g[k] for k in('interior','surface','pressure','KI','KS','M','MajOps','Num')]
Num.expm1=lambda s,x:s.mp.expm1(x)
MajOps.expm1=lambda s,x:M(x.v.exp()-1)
class Names:          # arithmetic with sets: the value of an expression is the set of the atoms that occur in it
    def __init__(s,*v): s.v=frozenset().union(*v)
    def _o(s,o): return o.v if isinstance(o,Names) else frozenset()
    def __add__(s,o): return Names(s.v,s._o(o))
    __radd__=__sub__=__rsub__=__mul__=__rmul__=__add__
    def __neg__(s): return s
    def __pow__(s,k): return s
class NamesOps:
    def c(s,x): return Names()
    exp=expm1=inv=sqrt=ln=lambda s,x:x
def classes():        # the atoms that are controlled in weight 1/2 only do not occur in the rows measured in weight 3/2
    N=lambda *k:Names(k); a={k:N(k) for k in('e','rho','y','chi','al','b','kap','u','tau','L1','Lp','B','Bp','J1','I2')}
    a['gr']=lambda f,h:N('V'+f,'V'+h); a['fl']=a['rd']=lambda f:N('V'+f); r=interior(NamesOps(),a)
    s=surface(NamesOps(),{k:N(k) for k in('e','T','Ti','iw','y','u','al','kap','X','tau','Bs','H1','H2','dh','dhb','Hs','Hs2')},1)
    return all(not r[i].v&{'Vchi','Lp','Bp'} for i in(1,2,4)) and all(not s[i].v&{'dhb','kap','X'} for i in range(4)) and {'Vchi','Lp','Bp'}<=r[0].v and 'dhb' in s[4].v and {'kap','X'}<=s[5].v
if __name__=="__main__":
    import rows,random
    from mpmath import mp,mpf
    mp.dps=60; random.seed(1); r=lambda:mpf(random.random())/3+mpf(1)/7; O=Num(mp); w=0; ctl=0
    for _ in range(20):
        a={k:r() for k in('rho','y','chi','al','b','kap','u','tau','L1','Lp','B','Bp','J1','I2')}; a['e']=r()/9; g={}
        def gr(f,h): return g.setdefault(tuple(sorted((f,h))),r())
        a['gr']=gr; fl={k:r() for k in('chi','al','b','u')}; rd={k:r() for k in fl}; a['fl']=fl.get; a['rd']=rd.get
        s={k:r() for k in('T','y','u','al','kap','X','tau','Bs','H1','H2','dh','dhb','Hs','Hs2')}; s['e']=a['e']; s['Ti']=1/s['T']; s['iw']=1/(1-s['T'])
        w=max([w]+[abs(x-y) for x,y in zip(rows.interior(O,a)+rows.surface(O,s,1),interior(O,a)+surface(O,s,1))]); b=dict(a); b['tau']*=mpf('1.001'); ctl=max(ctl,max(abs(x-y) for x,y in zip(rows.interior(O,b),interior(O,a))))
    print("largest difference %.1e, control (tau changed by 1e-3) %.1e"%(w,ctl)); assert w<mpf(10)**-50<ctl
    print("rows (2),(3),(5) contain no V_chi, L', B'; rows (S2),(S3),(S3') contain no h'(zeta-bar), kappa, X:",classes())
