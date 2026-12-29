"""geometry of a star (radii, circumferences, lapse, speeds, distance to the ergosurface); uses only the star file
python3 geometry.py star.txt ...   -> one JSON line per file"""
import sys, json, numpy as np
from check4d import Q, PI, Star, FD1, gauss
def pt(S, vp, z):
    """everything at points (varpi>0, z)"""
    U, om, rho, k, x = S.fl(vp, z); F = np.exp(2*U); m = np.exp(2*k)/F; h = Q("5e-4"); ps = lambda a, b: S.c0*S.fl(a, b)[4]
    pv = sum(c*(ps(vp+i*h, z)-ps(vp-i*h, z)) for i, c in FD1)/h; pz = sum(c*(ps(vp, z+i*h)-ps(vp, z-i*h)) for i, c in FD1)/h
    a, b, c = S.Ginv(F, om, rho); wt, wp, _, _ = S.ww(x); gm = (pv**2+pz**2)/(m*rho**2); n2 = -(a*wt**2+2*b*wt*wp+c*wp**2+gm)
    gpp = rho**2/F-F*om**2; gtp = F*om; Om = -gtp/gpp; N = rho/np.sqrt(gpp); n = np.sqrt(np.maximum(n2, Q("1e-60")))
    G = -(wt+Om*wp)/(N*n); up = wp/np.sqrt(gpp)/n; um = np.sqrt(gm)/n
    return dict(F=F, m=m, rho=rho, gpp=gpp, N=N, Om=Om, n2=n2/S.epss, p=(n2/S.epss-1)/2, vph=up/G, vm=um/G, v=np.sqrt(up**2+um**2)/G, chk=np.abs(G**2-1-up**2-um**2), x=x)
def diag(fn, nr=80, nt=41):
    S = Star(fn); f = float; e = f(S.e); o = dict(file=fn.split("/")[-1], e=round(e, 12), j=f(S.j), branch="+" if S.mu > 0 else "-", res=S.res, sig2=f(S.sig2))
    r = np.concatenate([[1e-3], np.linspace(0, 1, nr+1)[1:-1], [0.999]]); th = np.linspace(1e-3, np.pi/2, nt)
    R, T = [a.ravel().astype(Q) for a in np.meshgrid(r, th, indexing="ij")]; vp, z = R*np.sin(T), R*np.cos(T); D = pt(S, vp, z)
    q = D["p"]/(1-R*R)/S.e; i = int(np.argmin(q)); l = int(np.argmin(D["p"])); mx = int(np.argmax(D["p"])); v = int(np.argmax(D["v"]))
    P = lambda i: [round(f(R[i]), 3), round(f(T[i]), 3)]
    o.update(pc_over_epss=f(D["p"][0]), pc_over_epss_e=f(D["p"][0]/S.e), min_p_scaled=f(q[i]), at_min=P(i), pmin_over_epss=f(D["p"][l]), pmax_over_epss=f(D["p"][mx]), at_pmax=P(mx),
        n2min=f(D["n2"].min()), DEC=bool(np.all(D["p"] > -0.5)), vmax=f(D["v"][v]), at_vmax=P(v), vphi_max=f(np.abs(D["vph"]).max()), vmer_max=f(D["vm"].max()), norm_check=f(D["chk"].max()),
        F_min=f(D["F"].min()), lapse_min=f(D["N"].min()), gpp_min=f((D["gpp"]/vp**2).min()), smax_over_j=f(D["x"].max()/abs(S.j)), smin_over_j=f(D["x"].min()/abs(S.j)))
    gx, gw = gauss(40); sn = np.sqrt(1-gx*gx); B = pt(S, sn, gx); A = 4*PI*np.sum(gw*np.sqrt(B["gpp"]*B["m"])/sn)     # on S the gauge K=0 makes the metric of S diagonal
    Rc = np.sqrt(pt(S, np.array([Q(1)]), np.array([Q(0)]))["gpp"][0]); M = S.M
    RR = np.repeat(gx, 40); cc = np.tile(gx, 40); ss = np.sqrt(1-cc*cc); W = (gw[:, None]*gw[None, :]).ravel()*4*PI*RR/ss; V = pt(S, RR*ss, RR*cc); Vol = np.sum(W*np.sqrt(V["gpp"])*V["m"])
    gt = gx*PI/2; Lp = 2*PI*np.sum(gw*np.sqrt(pt(S, np.sin(gt), np.cos(gt))["m"])); Ra, Rv = np.sqrt(A/(4*PI)), (3*Vol/(4*PI))**(Q(1)/3)
    o.update(M_over_Rcirc=f(M/Rc), M_over_Rarea=f(M/Ra), M_over_Rvol=f(M/Rv), polar_over_equatorial=f(Lp/(2*PI*Rc)), volume_over_M3=f(Vol/M**3), epss_M2=f(S.epss*M*M))
    t = np.linspace(1e-3, np.pi/2, 91).astype(Q); rb, ct, st, _, _, _ = S.BL(np.sin(t), np.cos(t)); rE = M+np.sqrt(np.maximum(M*M-(S.a*ct)**2, 0))
    o.update(rBL_min_over_M=f((rb/M).min()), rBL_max_over_M=f((rb/M).max()), ergo_margin=f(((rb-rE)/M).min()), gtt_ext_max=f((-(1-2*M*rb/(rb*rb+(S.a*ct)**2))).max()))
    k = int(np.argmax(D["x"]*np.sign(f(S.j)))); o["ring_at"] = P(k); return o
if __name__ == "__main__":
    for fn in sys.argv[1:]: print(json.dumps(diag(fn)), flush=True)
