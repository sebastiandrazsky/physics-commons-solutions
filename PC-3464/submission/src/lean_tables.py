# Compares the coefficient lists of the Lean proof with data/polys2.txt and data/derived.txt, coefficient by coefficient (Section 2.4). Plain Python, not run by verify.sh.
# usage: python3 lean_tables.py <folder that contains PolysA.lean and PolysB.lean>
# Format in Lean: 'polydata NAME n := "( ... )"', nested lists over the exponents of u,v,q,c,b, then w; a leaf "a-b" holds the coefficients of m^0,m^1,... as digits base 2^64 of a (positive) and b (negative).
import re,sys,os
from lib import ROOT,polys,check,finish
def digits(n):
    o=[]
    while n: o.append(n&(2**64-1)); n>>=64
    return o
def decode(txt):
    out={}; st=[]
    for t in txt.split():
        if t=='(': st.append(0)
        elif t==')':
            st.pop()
            if st: st[-1]+=1
        else:
            a,b=(t.split('-')+['0'])[:2]
            for sg,x in ((1,a),(-1,b)):
                for i,c in enumerate(digits(int(x or 0))):
                    u,v,q,c_,b_=st[:-1]; k=(u,v,st[-1],i,q,c_,b_); out[k]=out.get(k,0)+sg*c
            st[-1]+=1
    return {k:x for k,x in out.items() if x}
L={}
for f in ('PolysA','PolysB'):
    for l in open(os.path.join(sys.argv[1],f+'.lean'),encoding='utf-8'):
        m=re.match(r'polydata (\w+)D \d+ := "(.*)"',l)
        if m: L[m.group(1)]=m.group(2)
P=polys('X Npp Nss Nps Ntp Nts ntt ap as'.split()); H=polys(fn=os.path.join(ROOT,'data','derived.txt')); P['Ntt']=P.pop('ntt'); P['at']=H['alphat']      # the Lean gauge field uses alpha_t
for n in ('Gtt','Gtp','Gts','Gpp','Gps','Gss'): P[n]=H[n]
for n,T in P.items():
    r={}
    for t in T: r[t[:7]]=r.get(t[:7],0)+t[7]
    check('%s: %d coefficients identical'%(n,len(r)),decode(L[n])==r)
finish('lean_tables')
