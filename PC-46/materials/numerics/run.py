"""resolution study: python3 run.py mu j ; writes star_mu..._N....text files into stars/"""
import solve as S, numpy as np, time, sys, os
Q=S.Q; mu=sys.argv[1]; j=sys.argv[2]; sg=1
lev=[(8,2,2),(10,2,3),(12,3,4),(14,4,5),(16,5,6),(18,6,7),(20,6,8),(22,7,9)]
if len(sys.argv)>3: lev=[lev[int(k)] for k in sys.argv[3].split(",")]
os.makedirs("stars",exist_ok=True)
# positive mu: branch X_0 > 0; negative mu: branch X_0 < 0 (the equations contain mu only through e = mu^2). Start from the leading solution at small |mu| on a medium grid, then continue in mu
d0=S.Disc(12,3); v=None; m1=abs(float(mu)); sgn="-" if float(mu)<0 else ""
for m in [m for m in (0.03,0.05,0.07,0.09) if m<m1]+[m1]:
    P=S.Prob(mu if m==m1 else sgn+str(m),j,d0,4); v=P.solve(P.guess(sg) if v is None else v,verbose=False)
old=(v,d0,4); print("start: X at first angle",float((d0.Bb[1]@P.split(v)[0][2])[0]/P.mu),"should be > 0",flush=True)
for Nr,J,NL in lev:
    t=time.time(); d=S.Disc(Nr,J); P=S.Prob(mu,j,d,NL)
    v=P.solve(S.embed(*old,d,NL),verbose=False)
    C,lp=P.split(v)
    R,_,_,_=P.residual(v)
    z=np.zeros(1,dtype=Q); f,f1=P.laws.cheb(lp[:NL],z); g,g1=P.laws.cheb(lp[NL:2*NL],z)
    s=d.y*(1-d.c**2)*(d.B[0]@C[2])
    fn=f"stars/raw_mu{mu}_j{j}_{Nr}_{J}_{NL}.txt"
    with open(fn,"w") as fh:
        fh.write(f"{mu} {j} {Nr} {J} {NL} {P.laws.S}\n"); fh.write("\n".join(np.format_float_scientific(x,precision=33) for x in v)+"\n")
    ch="%.1e"%float(np.max(np.abs(v-S.embed(*old,d,NL))))
    print(Nr,J,NL,"n",P.n,"|R|2 %.1e max %.1e step %.1e cond %.1e it %d"%(P.resnorm,float(np.max(np.abs(R))),P.hist[-1],P.cond,len(P.hist)),
      "tau %.18f L1 %.18f B1 %.18f"%(lp[-1],f[0],g[0]),"smin %.4f smax %.4f chg %s"%(s.min(),s.max(),ch),"%.0fs"%(time.time()-t),flush=True)
    old=(v,d,NL)
