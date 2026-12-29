"""Static stars with the law p = eps - eps_s (units eps_s = 1), Runge-Kutta integration of the Tolman-Oppenheimer-Volkoff
equations with ln n as the variable.     python3 static.py e1 e2 ...
prints the central pressure of the static star with M/R = e/(1+e/2)^2, then the largest mass and the largest M/R of the sequence"""
import numpy as np, sys, json
from scipy.integrate import solve_ivp
from scipy.optimize import brentq
def star(pc):
    # h = ln n enthalpy as variable: p=(x-1)/2 with x=exp(2h) (n^2=x eps_s), eps=(x+1)/2 ; dh/dr=-(m+4 pi r^3 p)/(r(r-2m)); integrate r^2, m/r^3 in h
    H=0.5*np.log(1+2*pc)
    def f(l,Y):              # l = H - h from 0 to H, Y=(w=r^2, z=m/r^3)
        w,z=Y; x=np.exp(2*(H-l)); p=(x-1)/2; eps=(x+1)/2
        g=(z+4*np.pi*p)/(1-2*w*z); dw=2/g      # dr/dl = r... : dl = r g dr  -> d(w)/dl = 2/g
        # dz/dl = (4 pi eps - 3 z) /(r) dr/dl = (4 pi eps-3z)/(w g)
        return [dw,(4*np.pi*eps-3*z)/(w*g)]
    x=np.exp(2*H); p0=(x-1)/2; e0=(x+1)/2; g0=4*np.pi*(e0/3+p0); l0=1e-6*H; w0=2*l0/g0
    # z = 4 pi/3 (eps_c + 3/5 eps' w)
    z0=4*np.pi/3*(e0-3/5*x*l0)
    s=solve_ivp(f,(l0,H),[w0,z0],method="DOP853",rtol=1e-13,atol=1e-16); w,z=s.y[:,-1]; r=np.sqrt(w); return z*r**3,r
def at(e):
    C=e/(1+e/2)**2; pc=brentq(lambda pc:(lambda m,r:m/r-C)(*star(pc)),1e-9,3,xtol=1e-15,rtol=1e-14); m,r=star(pc); return pc,4*np.pi/3*m*m/e**3,m
if __name__=="__main__":
    for e in map(float,sys.argv[1:]):
        pc,x,m=at(e); print(f"e {e} M/R {e/(1+e/2)**2:.6f} p_c/eps_s {pc:.12f} p_c/(eps_s e) {pc/e:.10f}")
    P=np.geomspace(.01,1000,400); A=[star(p) for p in P]; k=int(np.argmax([a[0] for a in A])); c=int(np.argmax([a[0]/a[1] for a in A]))
    print("max M sqrt(eps_s)",A[k][0],"at p_c",P[k],"M/R",A[k][0]/A[k][1],"; max M/R",A[c][0]/A[c][1],"p_c",P[c])
