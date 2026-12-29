# Control over all printed formulas: for every line "name = ..." of every formula block of proof.md the value is changed by +1 and the script that uses the block must FAIL.
# A line whose change is not noticed would be a formula that the certificates do not test. usage: python3 coverage.py [processes]
from lib import *
import subprocess
from concurrent.futures import ThreadPoolExecutor
M={}
for b in 'par Pc at tau nu axisgauge corner dual dualcoef dualgauge'.split(): M[b]=['closed_quick.py']
for b in ('charges','JJ'): M[b]=['charges.py']
for b in ('lorentz','Wid','start','bps'): M[b]=['positivity.py']
for b in ('C','Ccharges','Ccorner','Chorizon','lorentzC'): M[b]=['branchC.py']
M.update(horpar=['n3T.py'],jac=['jacobian.py'],AB=['nearhor.py','A'],nhA=['nearhor.py','A'],nhB=['nearhor.py','B'],nhC=['nearhor.py','C'],arealaw=['nearhor.py','C'],horizon=['horizon.py'],alphat=['horizon.py'],fold=['jacobian.py'],thin=['thinlimit.py'],dipole=['special_dip.py'])
names=[(b,l.split('=',1)[0].strip()) for b in dict.fromkeys(re.findall(r'```formulas:(\w+)',TEXT)) for l in blocks(b)]
def run(x):
    b,n=x; a=M[b]
    if n in ('mB','qB'): a=['nearhor.py','B']
    r=subprocess.run([sys.executable]+[os.path.join(HERE,a[0])]+a[1:],env=dict(os.environ,BAD=b+':'+n,QUICK='1',STOP='1'),capture_output=True,text=True); return b,n,r.returncode!=0 and 'FAIL' in r.stdout,r.stdout[-200:]+r.stderr[-300:]
with ThreadPoolExecutor(int(sys.argv[1]) if len(sys.argv)>1 else 2) as ex: R=list(ex.map(run,names))
miss=[(b,n,t) for b,n,ok,t in R if not ok]
for b,n,t in miss: print('NOT DETECTED',b,n,t)
check('%d printed formulas in %d blocks: every single change is detected'%(len(R),len(set(b for b,_,_,_ in R))),not miss)
finish('coverage')
