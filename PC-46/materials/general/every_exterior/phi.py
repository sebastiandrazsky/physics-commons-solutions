# condition (5.4): phi_l(1), l odd, radial ODE with the kink at r_1; own normalisation phi=r^(l-1) near 0, value divided by max|phi|
from two import *
from scipy.integrate import solve_ivp
def phi(l,xx):
    li,C,ci,S,Q=leading(xx); f=lambda L:(lambda r,v:[v[1],-4/r*v[1]-(L*L-(l-1)*(l+2)/r**2)*v[0]]); r0=.02
    a=solve_ivp(f(li),(r0,R1),[1,(l-1)/r0 - li**2*r0/(2*l+3)],rtol=1e-11,atol=1e-14); v=a.y[:,-1]; mx=abs(a.y[0]).max()
    v=[v[0],v[1]+(LAM2**2-C*li**2)/D*v[0]]; b=solve_ivp(f(LAM2),(R1,1),v,rtol=1e-11,atol=1e-14); return b.y[0,-1]/max(mx,abs(b.y[0]).max())
print('x     phi_l(1)/max|phi_l| for l=1,3,5,7,9')
for xx in (4.6,5,5.2,5.3,5.35,5.4,5.45,5.5,5.55,5.6,5.6576334,5.7): print('%.4f'%xx,' '.join('%8.4f'%phi(l,xx) for l in (1,3,5,7,9)))
