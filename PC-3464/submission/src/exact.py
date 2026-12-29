# FLINT helpers: rational function field and exact substitution into the integer polynomials
from ratfun import Field
from lib import *
def subst(K,T,u,v,w,m,q,c,b):
    """value of the term list T at rational functions of K (exact)"""
    X=(u,v,w,m,q,c,b); X=[K.r(x) for x in X]; top=[max(t[i] for t in T) for i in range(7)]
    def pw(p,n):
        o=[K._1]
        for _ in range(n): o.append(o[-1]*p)
        return o
    N=[pw(x.n,d) for x,d in zip(X,top)]; M=[pw(x.d,d) for x,d in zip(X,top)]
    F=[[N[i][j]*M[i][top[i]-j] for j in range(top[i]+1)] for i in range(7)]
    order=sorted(range(7),key=lambda i:-sum(len(p) for p in F[i]))    # expand the largest factors last
    def rec(items,l):
        if l==7: return K._1*sum(items.values())
        i=order[l]; g={}
        for e,x in items.items(): g.setdefault(e[i],{})[e]=x
        s=None
        for j,it in g.items():
            y=rec(it,l+1)*F[i][j]; s=y if s is None else s+y
        return s
    den=K._1
    for i in range(7): den=den*M[i][top[i]]
    return K.R(rec({t[:7]:t[7] for t in T},0),den)
def free(x,k):   # rational function independent of variable no. k
    return all(e[k]==0 for e in x.n.to_dict()) and all(e[k]==0 for e in x.d.to_dict())
def table(fn,K,names):
    """reads data/fn: lines 'name num = c * (terms)^e * ...' and 'name den = ...' ; names maps the letters used in the file to elements of K"""
    D={}; one=K.one
    for l in open(os.path.join(ROOT,'data',fn)):
        if ' = ' not in l or l.split(' = ')[0].split()[-1] not in ('num','den'): continue
        k,rhs=l.strip().split(' = ',1); nm,tag=k.rsplit(' ',1); f=rhs.split(' * ('); x=one*int(f[0])
        for g in f[1:]:
            body,e=g.rsplit(')^',1); s=0*one
            pol={}
            for t in body.split():
                a=t.split('*'); ex=tuple((y.split('^')[0],int(y.split('^')[1])) for y in a[1:]); pol[ex]=pol.get(ex,0)+int(a[0])
            for ex,co in pol.items():
                y=one*co
                for n,i in ex: y=y*names[n]**i
                s=s+y
            x=x*s**int(e)
        D.setdefault(nm,{})[tag]=x
    D={k:d['num']/d['den'] for k,d in D.items()}; bad=os.environ.get('BADTAB')      # control: BADTAB=name adds 1 to that function
    if bad in D: D[bad]=D[bad]+1
    return D
