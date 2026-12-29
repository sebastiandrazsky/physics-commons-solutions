# Thin-ring limit t -> 1 of the extremal branches A and B (Section 5.6), exact in Q(t,b,y), from data/charges_{A,B}.txt.
# Files: M/(3 pi/2), Q/(3 pi), J_S1/(8 pi), J_S2/(8 pi), D at L'=1; here M1, Q3, J1=J_S1/pi, J2=J_S2/pi, D.
from exact import *
K=Field(['t','b','y']); t,b,y=K.gens; one=K.one; ctx=K.ctx
def at1(x):
    """value at t=1 of a rational function without pole there, else None"""
    z=lambda P:sum((ctx.from_dict({(0,)+tuple(e[1:]):c}) for e,c in P.to_dict().items()),0*one.n)
    n,d=z(x.n),z(x.d); return None if d==0 else K.R(n,d)
for br in 'AB':
    ch=table('charges_%s.txt'%br,K,dict(t=t,b=b,y=y)); M,Q,D,J1,J2=ch['M'],ch['Q'],ch['D'],8*ch['J_S1'],8*ch['J_S2']; e=t-1; o=0*one
    lim=[at1(x) for x in (M*e,Q*e,J2*e,J1*e*e,D)]
    check(br+': (t-1)M, (t-1)Q, (t-1)J_S2, (t-1)^2 J_S1, D have finite limits that are not identically zero',all(x is not None and not x==o for x in lim))
    M0,Q0,J20,J10,D0=lim
    check(br+': (5.13) mass relation',M0**2==(4*Q0**2+J10*D0*4/3 if br=='A' else -1*J10*D0*4/3))
    jp=J20+Q0*D0*3/2; th=formulas('thin',dict(b=b,y=y),one)['ThB']
    check(br+': (5.13) J2+(3/2) Q3 D',jp==(o if br=='A' else th))
    if br=='B': check('B: at y=0 the area law is (A_H/A_c)^2 = Y^2-1, Y^2 = -J1 D/(3 Q3^2) = ((1+b^2)/(2b))^2',-1*J10*D0/(3*Q0**2)==((1+b*b)/(2*b))**2)
finish('thinlimit')
