from two import *
import time
f=lambda v:' '.join('%.0e'%w for w in v)
def line(tag,s,e,x=None,it=7):
    t=time.time(); x=s.solve(e,x,it=it); H=np.concatenate(s.total(x,e)); o=test(s,x,e); E=o['E']; dg=lambda r:max(r[a,b] for a in range(4) for b in range(4) if (a<2)==(b<2))
    print('%s e=%g LM,KI,KO=%d,%d,%d'%(tag,e,s.LM,s.KI,s.KO),'| max row on grid %.0e'%abs(H).max(),'| off grid: in',f(o['rows_i']),'out',f(o['rows_o']),'surf',f(o['bd']),'| interface chi %.0e jump'%o['chi_I'],f(o['jump0']),'grad',f(o['jump1']))
    print('    r_I %.5f..%.5f Theta/e2 %.0e X2 %.5f %.5f %.5f target %.5f J/e2 %.7f p/pst %.4f..%.4f | G-8piT in: %.0e of %.0e, tA %.0e of %.0e (sign flipped %.0e); out %.0e of %.0e, tA %.0e of %.0e (%.0e)'%(*o['rI'],o['Th'],*o['X2'],s.T,Jfluid(s,x,e),*o['p'],dg(E[0][0]),E[0][1].max(),E[0][0][:2,2:].max(),E[0][1][:2,2:].max(),E[0][2][:2,2:].max(),dg(E[1][0]),E[1][1].max(),E[1][0][:2,2:].max(),E[1][1][:2,2:].max(),E[1][2][:2,2:].max()))
    print('    L_i %.4f (%.4f) B_i %.3f (%.3f) steps'%(s.part(x)[2][0],s.sg*s.li,s.part(x)[3][0],s.a*s.C*s.li**2),f(s.hist),'t %.0f'%(time.time()-t),flush=True); return x
w=sys.argv[1]
if w=='main':
    s=Sol(.3,.5,5.4,6,12,24); x=None; print('a %.4f S %.4f Q %.3f'%(s.a,s.S,s.Q))
    for e in (1e-3,3e-4,1e-4,3e-5,1e-5): x=line('A',s,e,x)
if w=='large':
    s=Sol(.3,.5,5.4,6,12,24); x=None
    for e in (1e-3,3e-3,1e-2): x=line('A',s,e,x)
if w=='res':
    for L in ((2,8,14),(4,10,18),(4,12,24),(8,12,24)): line('A',Sol(.3,.5,5.4,*L),3e-4)
if w=='other':
    s=Sol(.1,.01+.99/4,5.6,6,12,24,m=lambda e:ts2(e,.1)); x=None; print('TS2 j=.1 a %.4f'%s.a)
    for e in (1e-3,3e-4,1e-4,3e-5): x=line('TS2',s,e,x)
    s=Sol(0.,1/3,5.65763339,6,12,24,m=curzon,a=.04); x=None; print('Curzon S %.1e'%s.S)
    for e in (1e-3,3e-4,1e-4,3e-5): x=line('Curzon',s,e,x)
if w=='control':
    e=3e-4; L=(4,12,24); E0=Ext([e,.3j*e**2,-.5*e**3])
    line('C0 no change',Sol(.3,.5,5.4,*L),e)
    line('C1 inner laws frozen',Sol(.3,.5,5.4,*L,freeze=True),e)
    line('C2 a^2Q<q',Sol(.3,.5,5.0,*L),e)
    def k(p,z): a,b,(k,kp,kz)=E0(p,z); return a,b,(k+.1*e*e*p*p,kp+.2*e*e*p,kz)
    line('C3 k_e not vacuum',Sol(.3,.5,5.4,*L,ext=lambda e:k),e)
    def om(p,z): a,(w,wp,wz),c=E0(p,z);R=np.hypot(p,z);return a,(w+.1*e*e*p*p*R,wp+.1*e*e*(2*p*R+p**3/R),wz+.1*e*e*p*p*z/R),c
    line('C4 omega_e not vacuum',Sol(.3,.5,5.4,*L,ext=lambda e:om),e)
    line('C5 shell: jump 0.1 of d_r kappa',Sol(.3,.5,5.4,*L,shell=.1),e)
