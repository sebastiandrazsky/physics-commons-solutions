# Controls: each change below must make a condition of range_check.py fail, or raise the residual of range_start.py. Then two margin runs.
# usage: range_controls.py
import json,os,range_check
from range_check import *
h=os.path.dirname(os.path.abspath(__file__)); S=json.load(open(os.path.join(h,'start9.json'))); F=facts(); P0=dict(PAR); P0.update(R0='3e10',nu='1e-8',c0='2.5e-7'); bad=[]
def res(P=None,S=S,F=F):
    ok=run(S,F,dict(P0,**(P or {})),False)[0]; return [x[0].split()[0] for x in ok if not x[1]]
def must_fail(n,r): print("CONTROL %-55s %s"%(n,'fails: '+' '.join(r) if r else 'HOLDS (control did not work)')); bad.append(not r)
r=res(); print("accepted parameters: all conditions hold:",not r); bad.append(bool(r))
for k,v in(('nu','1e-6'),('R0','1e9'),('c0','1e-5'),('hc','1e6'),('ck','1e-5')): must_fail("%s=%s"%(k,v),res({k:v}))
must_fail("j_0 divided by 50",res(F=dict(F,j0=F['j0']/50))); must_fail("F_3 times 3000",res(F=dict(F,F3=F['F3']*3000)))
S2=json.loads(json.dumps(S)); S2['res'][0][2]=1e-15; must_fail("residual 1e-15 of row (1) at order mu^2",res(S=S2))
S2=json.loads(json.dumps(S)); S2['chi0']=[[str(-A(x)*A('1e4')) for x in r] for r in S['chi0']]; must_fail("chi^(k), harmonic 0, times 1e4 in the path estimate",res(S=S2))
import range_start
s=range_start.Star(2,3,54,"4e11"); [s.step(n) for n in(1,2)]; big=lambda:max(float(r[n]) for r in s.residual() for n in(1,2)); a=big()
x=s.chi[1,0,3]; s.chi[1,0,3]=x*(1+A("1e-9")); b=big(); s.chi[1,0,3]=x; x=s.H[2,0]; s.H[2,0]=x+A("1e-9"); c=big(); s.H[2,0]=x
print("CONTROL residual of the orders 1, 2: %.0e; one coefficient of chi^(1) changed by 1e-9: %.0e; H^(2)_0 changed by 1e-9: %.0e"%(a,b,c)); bad.append(not(a<1e-25 and b>1e-9 and c>1e-9))
for n,P in(("nu=3.1623e-8 (e=1e-15)",dict(nu='3.1623e-8')),("100 C_S",dict(mCS='100')),("all bounds of step times 1.1, h_chi=1e6, c_0=1e-8",dict(mST='1.1',hx='1e6',c0='1e-8'))): r=res(P); print("MARGIN  %-55s %s"%(n,'holds' if not r else 'FAILS '+' '.join(r)))
r=res(dict(mST='1.1')); print("MARGIN  %-55s %s"%("all bounds of step times 1.1, accepted parameters",'holds' if not r else 'fails: '+' '.join(r)))
print("ALL CONTROLS FAIL AS THEY MUST:",not any(bad))
