from two import *
import re
for fn in ('main.out','other.out'):
    d={}; tag=None
    for l in open(fn):
        m=re.match(r'(\S+) e=(\S+) LM',l)
        if m: tag,e=m[1],float(m[2])
        m=re.search(r'X2 \S+ (\S+) \S+ target (\S+)',l)
        if m and 2e-5<e<4e-3: d.setdefault(tag,[[],[],float(m[2])]); d[tag][0].append(sqrt(e)); d[tag][1].append(float(m[1]))
    for t,(mu,X,T) in d.items(): c=np.polyfit(mu,X,2); print(t,'X^2 fit c0+c1 mu+c2 mu^2:',c[::-1],' formula (2.3):',T)
e=1e-3; s=Sol(.3,.5,5.4,4,12,24); x=s.solve(e); _,J,r=s.interface(x,e,True)
print('jump of second derivatives at interface (max over pp,zz,pz) chi,al,b,ka,u:',' '.join('%.1e'%v for v in abs(J[3:]).max((0,2))),' b_o-b_i (leading) %.1f'%(s.a*(LAM2**2-s.C*s.li**2)))
