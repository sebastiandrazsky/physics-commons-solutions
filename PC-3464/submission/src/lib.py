# Shared tools.
# (1) formulas(name, env): reads the block "```formulas:name" of ../proof.md and evaluates it, so that the checks use the formulas as they are printed in the text.
# (2) polys(names): the integer polynomials of data/polys2.txt as {name: [(eu,ev,ew,em,eq,ec,eb,coefficient)]}.
# (3) controls: BAD=name[,name] adds 1 to the named printed formula; BADPOLY=X:700 adds 1 to coefficient no. 700 of X.
import os,ast,re,sys,random
HERE=os.path.dirname(os.path.abspath(__file__)); ROOT=os.path.dirname(HERE)
TEXT=open(os.path.join(ROOT,'proof.md'),encoding='utf-8').read()
BAD=[x for x in os.environ.get('BAD','').split(',') if x]; USED=set()
class _Int(ast.NodeTransformer):                 # integer literals -> I(n), except in exponents
    def visit_BinOp(s,n):
        n.left=s.visit(n.left)
        if not isinstance(n.op,ast.Pow): n.right=s.visit(n.right)
        return n
    def visit_Constant(s,n): return ast.Call(func=ast.Name('I_',ast.Load()),args=[n],keywords=[])
def blocks(name):
    b=re.findall(r'```formulas:'+re.escape(name)+r'\n(.*?)```',TEXT,re.S)
    if not b: raise SystemExit('no block '+name+' in proof.md')
    out=[]
    for l in '\n'.join(b).split('\n'):
        l=l.split('#')[0].rstrip()
        if not l.strip(): continue
        if l[0]==' ' and out: out[-1]+=' '+l.strip()      # continuation lines are indented
        else: out.append(l)
    return out
_code={}
def formulas(name,env,one):
    """evaluates 'x = expression' lines in order; one = unit of the number type"""
    if name not in _code:
        L=[]
        for l in blocks(name):
            k,e=l.split('=',1); t=_Int().visit(ast.parse(e.strip().replace('^','**'),mode='eval')); L.append((k.strip(),compile(ast.fix_missing_locations(t),name+':'+k.strip(),'eval')))
        _code[name]=L
    d=dict(env); d['I_']=lambda n:one*n
    for k,co in _code[name]:
        d[k]=eval(co,{'__builtins__':{}},d)
        for x in (k,name+':'+k):
            if x in BAD: d[k]=d[k]+(Vec(one,one*0) if isinstance(d[k],Vec) else one); USED.add(x)
    del d['I_']; return d
def polys(names=None,fn=None):
    D={}; bad=os.environ.get('BADPOLY')
    with open(fn or os.path.join(ROOT,'data','polys2.txt')) as f:
        for _ in range(int(f.readline())):
            nm,k=f.readline().split()[:2]; T=[f.readline() for _ in range(int(k))]
            if names is None or nm in names: D[nm]=[tuple(map(int,l.split())) for l in T]
    if bad:
        n,i=bad.split(':'); 
        if n in D: t=D[n][int(i)]; D[n][int(i)]=t[:7]+(t[7]+1,)
    return D
def identities(name,env,one):
    """lines 'lhs == rhs' of a block ```identities:name ; returns [(text,truth value)]"""
    d=dict(env); d['I_']=lambda n:one*n; o=[]
    L=re.findall(r'```identities:'+re.escape(name)+r'\n(.*?)```',TEXT,re.S)
    if not L: raise SystemExit('no identities '+name)
    for l in '\n'.join(L).split('\n'):
        if not l.strip(): continue
        a,b=[eval(compile(ast.fix_missing_locations(_Int().visit(ast.parse(x.strip().replace('^','**'),mode='eval'))),name,'eval'),{'__builtins__':{}},d) for x in l.split('==')]
        o.append((l.strip(),bool(a==b)))
    return o
class Vec:                                       # pairs with the Lorentzian product a0 b0 - a1 b1
    def __init__(s,a,b): s.a,s.b=a,b
    def __add__(s,o): return Vec(s.a+o.a,s.b+o.b)
    def __sub__(s,o): return Vec(s.a-o.a,s.b-o.b)
    def __mul__(s,x): return Vec(s.a*x,s.b*x)
    __rmul__=__mul__
    def __eq__(s,o): return s.a==o.a and s.b==o.b
def dot(x,y): return x.a*y.a-x.b*y.b
# ---- integers modulo P=2^127-1 (used for tests at random points)
P=(1<<127)-1
class Mod:
    __slots__=('x',)
    def __init__(s,x): s.x=x%P
    def _c(o): return o.x if isinstance(o,Mod) else o
    def __add__(s,o): return Mod(s.x+Mod._c(o))
    __radd__=__add__
    def __neg__(s): return Mod(-s.x)
    def __sub__(s,o): return Mod(s.x-Mod._c(o))
    def __rsub__(s,o): return Mod(Mod._c(o)-s.x)
    def __mul__(s,o): return Mod(s.x*Mod._c(o))
    __rmul__=__mul__
    def __truediv__(s,o): return Mod(s.x*pow(Mod._c(o),-1,P))
    def __rtruediv__(s,o): return Mod(Mod._c(o)*pow(s.x,-1,P))
    def __pow__(s,k): return Mod(pow(s.x,k,P))
    def __eq__(s,o): return (s.x-Mod._c(o))%P==0
    def __hash__(s): return hash(s.x)
    def __repr__(s): return str(s.x)
    def sqrt(s):
        y=pow(s.x,(P+1)//4,P); return Mod(y) if y*y%P==s.x else None
def rnd(rng): return Mod(rng.randrange(2,P-1))
def ev(T,x):
    """value of a term list at x=(u,v,w,m,q,c,b)"""
    one=x[0]**0; top=[max(t[i] for t in T) for i in range(7)]; pw=[]
    for i in range(7):
        l=[one]
        for _ in range(top[i]): l.append(l[-1]*x[i])
        pw.append(l)
    if isinstance(x[0],Mod):
        pw=[[y.x for y in l] for l in pw]; s=0
        for t in T:
            y=t[7]
            for i in range(7):
                if t[i]: y=y*pw[i][t[i]]%P
            s+=y
        return Mod(s)
    s=one*0
    for t in T:
        y=one*t[7]
        for i in range(7):
            if t[i]: y=y*pw[i][t[i]]
        s=s+y
    return s
# ---- reporting
_all=[]
def check(name,ok,note=''):
    _all.append(bool(ok)); print(('PASS  ' if ok else 'FAIL  ')+name+('  ['+note+']' if note else ''),flush=True)
    if not ok and os.environ.get('STOP'): print('RESULT: FAIL (stopped)'); sys.exit(1)
def finish(title):
    miss=[b for b in BAD if b not in USED]
    if miss: print('control names not used:',miss)
    print('RESULT %s: %s'%(title,'PASS (%d checks)'%len(_all) if _all and all(_all) else 'FAIL'),flush=True); sys.exit(0 if _all and all(_all) else 1)
