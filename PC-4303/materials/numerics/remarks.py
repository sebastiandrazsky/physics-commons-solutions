"""Programs behind the two numerical remarks in submission/proof.md. The theorem and its proof do not use them.

  python3 remarks.py sphere   Section 10.3: candidates for minimizers of H_n(Z) = I(Z) - mu_n |Z|, mu_n = 16 pi n^2/3,
                              on the 3-sphere of radius n = 1 and n = 1.5; surplus of charges over the volume 2 pi^2 n^3.
  python3 remarks.py line     Section 1.4: equally spaced charges on a line in the potential
                              pi (x^2 + y^2) + (renormalized sum of 1/r). k neighbouring charges are replaced by m free
                              charges, m = 0, ..., k + 3; no lower energy should appear, and the window for the
                              chemical potential mu should not be empty.

Random starts with L-BFGS. The results are the best values found, not certified minima. Needs numpy and scipy.
"""
import sys
from math import pi

import numpy as np
from scipy.optimize import minimize


def pair(Y):
    """Pair energy of the points Y and its gradient."""
    d = Y[:, None] - Y[None]
    w = 1 / (np.sqrt((d ** 2).sum(-1)) + np.eye(len(Y))) - np.eye(len(Y))
    return w.sum() / 2, -(d * (w ** 3)[..., None]).sum(1)


def sphere(n, numbers, starts, rng):
    mu, volume, best = 16 * pi * n * n / 3, 2 * pi ** 2 * n ** 3, []

    def f(x):
        Y = x.reshape(-1, 4)
        s = np.linalg.norm(Y, axis=1, keepdims=True)
        Z = n * Y / s
        e, g = pair(Z)
        return e, (n * (g - (g * Z).sum(1, keepdims=True) * Z / n ** 2) / s).ravel()

    for N in numbers:
        opt = dict(maxiter=4000, ftol=1e-15, gtol=1e-9)
        e = min(minimize(f, rng.normal(size=4 * N), jac=True, method="L-BFGS-B", options=opt).fun for _ in range(starts))
        best.append((e - mu * N, N))
        print(f"  n={n} N={N}: H = {e - mu * N:.5f}", flush=True)
    H, N = min(best)
    print(f"n={n}: best N = {N}, volume = {volume:.2f}, surplus/n = {(N - volume) / n:.3f}", flush=True)


def line(a, k, rng, J=1500, starts=30):
    j = np.arange(-J, J + 1)
    fixed = j[(j < 0) | (j >= k)] * a
    shift = 2 * (1 / (a * np.arange(1, J + 1))).sum()

    def f(y):
        Y = y.reshape(-1, 3)
        e, g = pair(Y)
        dz = Y[:, 2, None] - fixed
        r2 = (Y[:, 0] ** 2 + Y[:, 1] ** 2)[:, None] + dz ** 2
        q = r2 ** -1.5
        v = pi * (Y[:, 0] ** 2 + Y[:, 1] ** 2) + (r2 ** -0.5).sum(1) - shift
        h = np.column_stack([2 * pi * Y[:, 0] - Y[:, 0] * q.sum(1), 2 * pi * Y[:, 1] - Y[:, 1] * q.sum(1), -(dz * q).sum(1)])
        return e + v.sum(), (g + h).ravel()

    P = np.zeros((k, 3))
    P[:, 2] = np.arange(k) * a
    EP, lo, hi, gap = f(P.ravel())[0], -np.inf, np.inf, None
    for m in range(k + 4):
        E = 0.0
        if m:
            opt = dict(maxiter=3000, ftol=1e-14, gtol=1e-8)
            E = min(minimize(f, np.column_stack([rng.normal(size=(m, 2)) * .4, rng.uniform(-.8 * a, (k - .2) * a, m)]).ravel(),
                             jac=True, method="L-BFGS-B", options=opt).fun for _ in range(starts))
        if m < k:
            lo = max(lo, (EP - E) / (k - m))
        elif m == k:
            gap = E - EP
        else:
            hi = min(hi, (E - EP) / (m - k))
    print(f"spacing {a}, k={k}: best energy with k charges minus energy of the line {gap:+.1e}; "
          f"window for mu [{lo:.4f}, {hi:.4f}] {'not empty' if lo <= hi else 'EMPTY'}", flush=True)


if __name__ == "__main__":
    if "sphere" in sys.argv:
        g = np.random.default_rng(5)
        sphere(1.0, range(20, 26), 8, g)
        sphere(1.5, range(67, 75), 6, g)
    if "line" in sys.argv:
        g = np.random.default_rng(5)
        for a, ks in ((1.5, (1, 2, 3, 4)), (2.0, (1, 2, 3))):
            for k in ks:
                line(a, k, g)
