# rational functions over Z with gcd cancellation (python-flint)
from flint import fmpz_mpoly_ctx, Ordering
class Field:
    def __init__(s,names):
        s.ctx=fmpz_mpoly_ctx.get(list(names),Ordering.lex); g=s.ctx.gens(); one=g[0]**0; F=s
        class R:
            __slots__=('n','d')
            def __init__(a,n,d=None,red=True):
                if d is None: a.n,a.d=n,one; return
                if n==0: a.n,a.d=n,one; return
                if red:
                    h=n.gcd(d); n=n//h; d=d//h
                a.n,a.d=n,d
            def __add__(a,b): b=F.r(b); return R(a.n+b.n,a.d) if a.d==b.d else R(a.n*b.d+b.n*a.d,a.d*b.d)
            __radd__=__add__
            def __neg__(a): return R(-1*a.n,a.d,False)
            def __sub__(a,b): return a+(-F.r(b))
            def __rsub__(a,b): return F.r(b)-a
            def __mul__(a,b):
                if type(b).__name__=='Vec': return NotImplemented
                b=F.r(b)
                g1=a.n.gcd(b.d) if a.n!=0 else one; g2=b.n.gcd(a.d) if b.n!=0 else one
                return R((a.n//g1)*(b.n//g2),(a.d//g2)*(b.d//g1),False) if a.n!=0 and b.n!=0 else R(0*one)
            __rmul__=__mul__
            def __truediv__(a,b): b=F.r(b); assert b.n!=0; return a*R(b.d,b.n,False)
            def __rtruediv__(a,b): return F.r(b)/a
            def __pow__(a,k): return R(a.n**k,a.d**k,False)
            def __eq__(a,b): return (a-F.r(b)).n==0
            def __repr__(a): return F.fs(a.n)+' / '+F.fs(a.d)
            def sub(a,**kw): return a
        s.R=R; s.gens=[R(x) for x in g]; s.one=R(one); s._1=one
    def r(s,x): return x if isinstance(x,s.R) else s.R(s._1*x)
    def fs(s,p,L=300):
        if p==0: return '0'
        f=p.factor(); return '*'.join(([str(f[0])] if f[0]!=1 or not f[1] else [])+[('(%s)'%a if len(str(a))<L else '<%d terms>'%len(a))+('^%d'%e if e>1 else '') for a,e in f[1]])
