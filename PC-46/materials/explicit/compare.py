# second_constants.py against consts.py at a/M=1/2, 5/8, 1, quantity by quantity
import second_constants as M, consts as C
from flint import arb
from fractions import Fraction as Q
N=lambda x: float(arb(x).abs_upper().log())/2.302585092994046
for j in("0.5","0.625","1"):
    C.run(Q(j),C.PAR,False); D=dict(C.ALL); o=M.chain(arb(j).mid()); r=o['raw']; L=o['lst']
    sec=dict(slope=o['b0'],X=o['X'],E=o['E'],B=o['B'],fv=r['fv'],Sv=r['Sv'],G=r['g'],d=r['d'],dX=r['Xp'],cs=r['cs'],Cc=r['Cc'],CN=r['CN'],vt=r['vt'],at=r['at'],bt=r['bt'],
      alt=r['alt'],kt=r['kt'],dBt=r['Bt'],v_t=r['vvt'],K=r['K'],Kp=r['Kp'],Ctot=r['Ctot'],CM=r['CM'],CS=r['CS'],BB=r['fB'],b_ast=r['bst'],h1=abs(r['h01']),h3=abs(r['h03']),v0=r['V0'],
      cc=L['chi core'],v=L['v'],a=L['a'],b=L['b'],laws=L['laws'])
    lg=dict(eps3=o['eps3'],CL=o['CL'],SL=o['SL'],Q=o['Q'])
    out={}
    for k,x in sec.items(): out[k]=float(arb(x).abs_upper()/arb(D[k]).abs_upper())-1
    for k,x in lg.items(): out[k]=10**(float(arb(x).mid())-N(D[k]))-1
    eq=[k for k in out if abs(out[k])<1e-9]; print("a/M=%s: %d of %d quantities agree to 1e-9:"%(j,len(eq),len(out)),eq); print("   different, second/first-1:",{k:'%.2e'%v for k,v in out.items() if abs(v)>=1e-9})
    w=[1,1,1,1,1e26,1,1,1e26,1e26,1,1e26]
    print("   rows, log10 (second/first):",['%.4f'%(float(o['Ki'][i].mid())-N(D['row%d'%(i+1)])+__import__('math').log10(w[i])) for i in range(11)])
    print("   log10 v_0: second %.3f first %.3f ; log10 of the bound of theta_0 in consts.py %.2f, in second_constants.py the value 2u_0(pole) is used"%(N(r['V0']),N(D['v0']),N(2*D['u00'])))
