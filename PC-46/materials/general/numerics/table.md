# Bodies with a prescribed exterior that is not Kerr: test results

Floating point (113-bit residuals), no error bounds, nothing here is proved. Every number is produced by `check.py`, which does not use the solver.

**Bodies** (finest resolution). $q=-M_2/M^3$; Kerr with the same spin has $q=j^2$.

| body | exterior (family (1): see README) | $M/R$ | $J/M^2$ | $q$ | Kerr's $q$ | $-MM_2/J^2$ | $p/\varepsilon_s$ at $r=0.01$ | min $\hat p$ | slip on $S$ | leading law |
|---|---|---|---|---|---|---|---|---|---|---|
| Q15 | family (1), more oblate than Kerr | 0.0476 | 0.30 | 0.1500 | 0.0900 | 1.6667 | 0.014913 | 0.2983 | 0.201 to 0.202 | 0.268 |
| Q0 | family (1), $M_2=0$ | 0.0907 | 0.30 | 0.0000 | 0.0900 | 0.0000 | 0.032383 | 0.3239 | -0.516 to -0.515 | -0.610 |
| TS2 | Tomimatsu-Sato $\delta=2$ | 0.0196 | 0.60 | 0.5200 | 0.3600 | 1.4444 | 0.002959 | 0.1480 | -0.581 to -0.579 | -0.669 |

$\hat p=p/(\varepsilon_se(1-r^2))$ on 264 points with $r\le0.995$; minimum of $(\varepsilon+p)u_t^2/\varepsilon_s$ from the Einstein tensor, r between 0.3 and 0.95: 0.9048, 0.8191, 0.9608 (positive, so $u$ is timelike); slip is $\partial_r(s/\varpi^2)/\mu$ on the surface.

**Resolution ladder.** FLUID: largest component of $P^2+(\varepsilon+p)P$ divided by $\varepsilon_s^2$, $P^a{}_b=G^a{}_b/8\pi-p\delta^a_b$; it is zero exactly for a perfect-fluid tensor and is linear in a small deviation. LAW: $|\varepsilon-p-\varepsilon_s|/\varepsilon_s$, with $p,\varepsilon$ from the Einstein tensor alone. Jump 0, jump 1: largest jump of the metric and of its first derivatives across the surface.

| body | resolution | FLUID | same, $r\le0.95$ | LAW | $\vert p\vert/\varepsilon_s$ on $S$ | jump 0 | jump 1 | $p/\varepsilon_s$ at $r=0.01$ |
|---|---|---|---|---|---|---|---|---|
| TS2 | (10, 2, 3) | 1.1e-06 | 1.2e-07 | 2.2e-06 | 5.4e-07 | 1.4e-10 | 1.9e-09 | 0.002959319216 |
| TS2 | (14, 4, 5) | 1.7e-10 | 3.5e-11 | 3.5e-10 | 8.8e-11 | 1.5e-14 | 1.6e-13 | 0.002959114733 |
| TS2 | (18, 6, 7) | 2.4e-13 | 1.2e-14 | 4.8e-13 | 1.2e-13 | 1.2e-17 | 1.3e-16 | 0.002959114731 |
| TS2 | (22, 8, 9) | 5.5e-17 | 1.9e-18 | 1.1e-16 | 2.8e-17 | 1.8e-21 | 2.0e-20 | 0.002959114731 |
| Q0 | (10, 2, 3) | 3.4e-05 | 3.6e-06 | 5.8e-05 | 1.5e-05 | 2.4e-07 | 1.1e-06 | 0.032385086210 |
| Q0 | (14, 4, 5) | 4.5e-07 | 2.5e-08 | 9.1e-07 | 2.3e-07 | 7.9e-11 | 1.8e-09 | 0.032383179038 |
| Q0 | (18, 6, 7) | 1.1e-09 | 1.2e-10 | 2.1e-09 | 5.4e-10 | 2.8e-13 | 2.6e-12 | 0.032383172110 |
| Q0 | (22, 8, 9) | 3.6e-12 | 3.6e-13 | 7.3e-12 | 1.8e-12 | 7.4e-16 | 9.5e-15 | 0.032383172114 |
| Q0 | (26, 10, 11) | 2.1e-14 | 8.8e-16 | 4.1e-14 | 1.0e-14 | 3.8e-18 | 3.5e-17 | 0.032383172114 |
| Q15 | (10, 2, 3) | 8.4e-06 | 1.5e-06 | 1.7e-05 | 4.4e-06 | 4.1e-09 | 3.6e-08 | 0.014899369277 |
| Q15 | (14, 4, 5) | 1.7e-08 | 1.1e-09 | 3.3e-08 | 8.4e-09 | 1.0e-12 | 3.7e-11 | 0.014912980573 |
| Q15 | (18, 6, 7) | 2.7e-11 | 1.2e-12 | 5.4e-11 | 1.4e-11 | 4.0e-15 | 3.6e-14 | 0.014912988971 |
| Q15 | (22, 8, 9) | 4.6e-14 | 1.9e-15 | 9.3e-14 | 2.3e-14 | 7.0e-18 | 4.1e-17 | 0.014912988988 |
| Q15 | (26, 10, 11) | 1.4e-16 | 6.0e-18 | 2.9e-16 | 7.2e-17 | 1.3e-20 | 8.9e-20 | 0.014912988988 |

**Controls** (finest resolution; jump 0 / jump 1). They must be far larger than the row above, and they are.

| body | right exterior | Kerr, same $M,J$ | $\Delta q$ | $q$ changed by $\Delta q$ | $L_1$ changed by $10^{-4}$: FLUID, $r\le0.95$ |
|---|---|---|---|---|---|
| Q15 | 1.3e-20 / 8.9e-20 | 1.7e-05 / 4.5e-05 | 1.50e-04 | 4.1e-08 / 1.1e-07 | 9.8e-07 |
| Q0 | 3.8e-18 / 3.5e-17 | 2.2e-04 / 5.4e-04 | 9.00e-05 | 2.2e-07 / 5.4e-07 | 2.1e-06 |
| TS2 | 1.8e-21 / 2.0e-20 | 2.7e-06 / 7.7e-06 | 5.20e-04 | 8.6e-09 / 2.5e-08 | 5.8e-07 |

**Moments from the surface data of the body alone** (least squares; starting values wrong by 1 % in $M$, 3 % in $J$, $0.05j^2$ in $q$), and the best Kerr metric with free $M,J$.

| body | $M/e-1$ | error of $J/M^2$ | error of $q$ | largest mismatch | best Kerr: $M/e$, $J/M^2$ | mismatch of best Kerr |
|---|---|---|---|---|---|---|
| Q15 | 8.0e-20 | 2.1e-20 | 2.3e-17 | 7.6e-20 | 0.999925, 0.30017 | 3.7e-05 |
| Q0 | 4.8e-18 | 4.3e-18 | 9.0e-16 | 3.0e-17 | 1.000459, 0.29927 | 4.4e-04 |
| TS2 | -3.3e-19 | 2.5e-17 | -3.6e-16 | 2.1e-18 | 0.999968, 0.60012 | 6.4e-06 |
