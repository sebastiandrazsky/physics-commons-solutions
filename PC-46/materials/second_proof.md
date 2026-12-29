# A perfect-fluid body with an exact Kerr exterior: second proof of the existence step

This text gives a second proof, by a different method, of the hardest step in the existence theorem of `proof.md`: for every a/M ≠ 0 and small M/R there is a perfect-fluid body with rotation and meridional circulation whose exterior is exactly the Kerr metric. It has not been refereed by a journal. No part of it has been checked in Lean. The existence of a body with rotation, meridional circulation and an exactly Kerr exterior is also proved in Lean (folder `lean` for a = M, folder `lean_every_spin` for every a/M ≠ 0), with another argument for the existence step. The set-up (Sections 2 to 6 of `proof.md`) has one proof and is used here without repeating it. The hardest step, from the explicit solution at μ = 0 to an exact solution, is proved here a second time by a different method. So there are two written proofs of the existence step, not two written proofs of the whole theorem.

## 0. Statement, what is new, limits

Units G = c = 1, signature (-,+,+,+). Kerr has mass M and angular momentum per mass a.

> **Theorem K.** For every real j ≠ 0 there is e_0(j) > 0 such that for every 0 < e < e_0(j) there are a stationary, axisymmetric Lorentzian metric g of class C¹ on R x R³ and a set 𝓑 ⊂ R³, the image of the closed unit ball under a smooth, rotation-equivariant diffeomorphism of R³, with these properties.
> 1. Outside 𝓑, g is exactly the Kerr metric with M = e and a = je, so a/M = j, in one global Kerr-Schild chart. There is no horizon and no ring outside 𝓑.
> 2. On 𝓑, g is smooth up to the boundary from inside, and G_ab = 8πT_ab with a perfect fluid of energy density ε, pressure p and four-velocity u.
> 3. The fluid is barotropic: p = ε - ε_s with a constant ε_s > 0. So dp/dε = 1.
> 4. ε > 0 on 𝓑, p > 0 in the interior, p = 0 on the boundary.
> 5. u is smooth on 𝓑 and tangent to the boundary. u_φ is not identically 0, and u also has a component in the planes through the axis.

The boundary of 𝓑 lies at radius R = 1+O(e). So M/R = e(1+O(e)). Multiplying g by a constant gives every mass M > 0. The question behind the theorem is entry PC-46 of Physics Commons, the perfect-fluid source of the Kerr metric.

**Limits.**
- M/R is small. This proof gives no value of e_0(j). For 1/2 ≤ |j| ≤ 1 a value is proved in `explicit/explicit.md` by another argument. At leading order the central pressure in this family is positive only for e(119.6 j² - 1.4) < 1 (Section 8.1), so e_0(j) must be small when |j| is large.
- Nothing is claimed about stability, uniqueness or formation.
- The flow is not a pure rotation. It has a meridional circulation of the same order as the rotation: the body is a swirling vortex ring that fills the ball. Circular flow is not treated here; `converse/converse.md` excludes two classes of weakly gravitating bodies with circular flow.
- The law is the stiffest causal one (sound speed 1), an idealisation. The proof is carried out only for this law. The energy density jumps from ε_s to 0 at the surface.
- The proof uses compactness at one place (Theorem 4.1), so it gives no explicit constants.

**What is new and what is not.** New, as far as the search in `prior_work.md` shows, is the existence of the whole body. This text adds only a second proof of the existence step. Not new are the following points. The references are in `prior_work.md`.
- Perfect-fluid layers near a surface in Kerr: W. Roos, Gen. Relativ. Gravit. 7 (1976) 431. Only the abstract was available.
- The use of a meridional circulation, with a stream function f(r)sin²θ and a swirl proportional to it. It is in the public work log that belongs to Physics Commons submission #8853 (entry of 24 December 2026, 10:15 UTC).
- Formal power series for a barotropic law that agree with Kerr at every order. They are in the same log (entries of the same day). Convergence is left open there, and the submission does not claim that a body exists.
- The flow at leading order, which is a known spherical vortex with swirl. The log uses the same one.

The log was public before this proof was completed, and no independence from it is claimed.

**Shared with `proof.md`.** The following statements are taken from its Sections 2 to 6 and not proved again. They are restated in Section 1.
- (T1) The reduction of Einstein's equations to (U), (ω), (Y), (k), (ψ), and the matching theorem (Proposition 2.2, Lemma 2.3, Theorem 3.1).
- (T2) The scaling and the exact problem 𝓕(Ξ;μ) = 0 (Section 4), with the form of the interior equations (Lemma 4.1) and of the boundary conditions (Lemma 4.2).
- (T3) The explicit solution Ξ_0 at μ = 0 (Lemma 5.1, Theorem 5.2) and the identity (5.1).
- (T4) The statement for finitely many harmonics (Lemmas 6.1 and 6.2).

**Proved in a different way.** The step from Ξ_0 to an exact solution for small μ > 0 is Theorem E below. `proof.md` proves it in its Sections 7 to 11. Nothing from those sections is used here. The means here are:
- spaces of functions on a complex domain Dom(s,K) that moves with the unknown stream function s, with weights at the critical curve of s (Sections 2, 3);
- an a priori estimate and a Fredholm index argument for the overdetermined linear problem, instead of an explicit inverse (Section 4);
- a Newton iteration on shrinking domains (Section 6).

Regularity, positive pressure and the global chart (Sections 7, 8) are also proved here again, from (T1) to (T4).

> **Theorem E.** Let j > 0. There are K_0, μ_0 > 0 and C such that for 0 < μ < μ_0 the exact problem 𝓕(Ξ;μ) = 0 has a real solution Ξ = (χ,α,b,κ,u;X;L,B;τ) with: L, B holomorphic in |s| < K_0; |s| ≤ C < K_0/2 on the ball; χ,α,b,κ,u smooth functions of (ϖ²,z) on the closed ball, even in z; and all differences to Ξ_0 are ≤ Cμ, for the five fields in C² of the closed ball, for L, B in C³ on |s| < K_0.

**Idea of the proof.** On the surface there are two boundary conditions too many for every angular harmonic. They must be met by the two laws L(s), B(s), which are functions of one variable composed with the unknown s. In characteristic coordinates ζ = z+iϖ, η = z-iϖ the extra conditions become integrals of L(s), B(s) along lines ζ = const. On each line s has a saddle point. Near it the integral acts on L, B like half an integration. So the inverse costs half a derivative, and one gets it back from the right choice of weights. The equations have one helpful feature: the equations for ω, Y and U contain no derivative of s. Without it the scheme would lose a derivative in each step.

## 1. The problem

### 1.1 What is taken over
Fix j > 0 (for j < 0 replace φ by -φ). (ϖ,φ,z) are cylindrical coordinates, r² = ϖ²+z², S = {r = 1}. Put ρ = r², y = ϖ², f^♭ = ϖ⁻¹∂_ϖf, Lap_nf = ∂_z²f+∂_ϖ²f+(n-2)f^♭. Dots and ∇ refer to dϖ²+dz². Further e = μ², σ_e = 1-16e/5, ε_s = (3e/4π)σ_e, c_0 = (3e/4π)^{1/2}e, τ̂ = e^{-2e}(1+e³τ),
U_0 = (ρ-3)/2, U_1 = (9/10)ρ-(9/20)ρ²-9/20, β_1 = (3/4)ρ-(1/4)ρ².

The metric is g = G_ABθ^Aθ^B+m(dϖ²+dz²), θ^A = dx^A+K^A, with G_tt = -F, G_tφ = Fω, G_φφ = Y²/F-Fω², F = e^{2U}, m = e^{2k}/F. The fluid is given by a stream function ψ and one-form components w_t(ψ), w_φ(ψ): n_bu = w_Aθ^A+v_idx^i, v_i = Y⁻¹ε_ij∂_jψ, n_b² = ε+p, and

  2p = -G^{AB}w_Aw_B-|∇ψ|²/(mY²)-ε_s.                                                           (1.1)

**(T2), scaling.** With s = yχ and R = 1+e²(β_1+b):

  U = eU_0+e²U_1+e³u, ω = e²yα, Y = ϖR, k = e²(β_1+κ), ψ = c_0s, w_φ = c_0L(s), w_t = -(ε_s(τ̂+2e²B(s)))^{1/2}.

L(0) = B(0) = 0. Put L_1 = L(s)/s, I_1 = s⁻¹∫_0^s(τ̂+2e²B)^{1/2}, I_2 = s⁻²∫_0^sL. The equations (ψ), (ω), (Y), (k) minus a multiple of (Y), (U), divided by the right powers of e and ϖ, are 𝓕_i = 𝓕_i⁰+μN_i = 0 with

  𝓕_1⁰ = Lap_5χ+y⁻¹LL'(s)-B'(s),  𝓕_2⁰ = Lap_5α-12y⁻¹L(s),  𝓕_3⁰ = Lap_4b,  𝓕_4⁰ = 2Lap_2κ,
  𝓕_5⁰ = Lap_3u-6κ-12B(s)+r∂_rb-g_0(ρ),                                                          (1.2)

g_0 a polynomial. N_i is a holomorphic function of μ, ρ, y, τ, the values χ,α,b,κ,u, the numbers L_1, B(s), I_1, I_2, and the arguments in this table, as long as these stay in a bounded set and |μ| < μ_1 (μ_1 depends on the set):

| equation | first derivatives that occur in N_i | L'(s), B'(s) |
|---|---|---|
| 𝓕_1 (for χ) | of χ, b | yes |
| 𝓕_2 (for α) | of α, b, u | no |
| 𝓕_3 (for b) | none | no |
| 𝓕_4 (for κ) | of χ, α, u | allowed |
| 𝓕_5 (for u) | of α, b, u | no |

The derivatives occur only through ∇f.∇g, f^♭, yf^♭, r∂_rf. The expression f^♭ without the factor y occurs only as b^♭ in 𝓕_1 and as b^♭, u^♭ in 𝓕_2. No derivative of κ occurs in any N_i, and no second derivative. (This is Lemma 4.1 of `proof.md` and is read off its formula (4.4).)

**(T3).** λ = 5.76345919689... is the first positive zero of the spherical Bessel function j_2, j_1(λ) < 0, A = 5j/(2λ), G(ρ) = 1-j_1(λr)/(rj_1(λ)). G is entire in ρ, G(1) = G'(1) = 0, and G > 0, G' < 0 on [0,1). The explicit solution Ξ_0 has χ_0 = AG(ρ), L_0(s) = λs, B_0(s) = λ²As, b_0 = Im h_0/ϖ with an odd cubic h_0, and a constant X_0 ≠ 0. All its fields are polynomials in y with coefficients that are entire in ρ. For holomorphic h

  Lap_3[½(ηh(ζ)+ζh(η))] = 3(h'(ζ)+h'(η))-r∂_r[(h(ζ)-h(η))/(ζ-η)].                                 (1.3)

**(T4).** (Lemma 6.2 with its data q_1, q_2, d_0, d_2 equal to 0.) For all polynomials d_1, d_3 in x = sin²θ there are polynomials L_*, B_* without constant term and functions χ_*, α_*, finite sums of harmonics, with s_0 = yχ_0 and

  Lap_5χ_*+λ²χ_* = B_*'(s_0)-λy⁻¹(sL_*)'(s_0),  Lap_5α_* = 12(λχ_*+y⁻¹L_*(s_0)),
  χ_* = α_* = 0, ∂_rχ_* = d_1, ∂_rα_* = d_3 on S.                                                  (1.4)

Lemma 6.1: for n = 5 and even l the regular radial solutions r⁻¹j_{l+1}(λr) of Lap_5+λ² do not vanish at r = 1.

### 1.2 Characteristic coordinates
ζ = z+iϖ and η = z-iϖ are treated as independent complex variables. Then ρ = ζη and y = -(ζ-η)²/4. Real points have η = conj ζ, 0 ≤ y ≤ ρ ≤ 1. A function of (ρ,y) is the same as a function of (ζ,η) that is invariant under (ζ,η) → (η,ζ) and (ζ,η) → (-ζ,-η). D_ζ, D_η are the partial derivatives in the coordinates (ζ,η). ∂_ρ|_ζ, ∂_ζ|_ρ belong to the coordinates (ζ,ρ), and f_ρ, f_y to the coordinates (ρ,y). Then

  ∂_ρ|_ζ = ζ⁻¹D_η,  ζ∂_ζ|_ρ = ζD_ζ-ηD_η,  r∂_r = ζD_ζ+ηD_η,                                        (1.5)
  D_ζf = ηf_ρ-½(ζ-η)f_y, D_ηf = ζf_ρ+½(ζ-η)f_y, so f_ρ = (D_ζf+D_ηf)/(ζ+η), f^♭ = 2f_ρ+2f_y = -2(D_ζf-D_ηf)/(ζ-η),   (1.6)
  ∇f.∇g = 2(D_ζfD_ηg+D_ηfD_ζg),  yf^♭ = ½(ζ-η)(D_ζ-D_η)f,
  Lap_nf = 4D_ζD_ηf+2(n-2)(D_ζf-D_ηf)/(η-ζ) = 4ρf_ρρ+8yf_ρy+2nf_ρ+4yf_yy+2(n-1)f_y.                 (1.7)

Let ν = (n-2)/2 and f̂ = (η-ζ)^νf. Differentiating, D_ηD_ζf̂ = (η-ζ)^ν[D_ζD_ηf+ν(D_ζf-D_ηf)/(η-ζ)]-ν(ν-1)(η-ζ)⁻²f̂. So Lap_nf+Λf = g with a constant Λ is the same as

  D_ηD_ζf̂ = ¼(η-ζ)^νg-V_νf̂,  V_ν = ν(ν-1)(η-ζ)⁻²+Λ/4.                                             (1.8)

### 1.3 The boundary conditions on the complexified sphere
On S, ρ = 1, η = 1/ζ, and y = x := -(ζ-1/ζ)²/4 = ½-¼(ζ²+ζ⁻²) (= sin²θ for |ζ| = 1). If a symmetric function g(ζ,η) is given near S, then by (1.5)

  ζD_ζg = ½(r∂_rg+ζ(d/dζ)g(ζ,1/ζ)) on S.                                                           (1.9)

So the value and r∂_rg on S are equivalent to the value and ζD_ζg on S. If g = 0 on S, then ζD_ζg = ηD_ηg = ½r∂_rg on S, and this is a function of x.

*The free function.* Write b = (h(ζ)-h(η))/(ζ-η)+b_*, with h odd, holomorphic, and b_* = 0 on S. Let b_S(x) = ζD_ζb_*|_S. Let h_* be the odd function near |ζ| = 1 with h_*'(ζ) = (1-ζ⁻²)b_S(x(ζ)). It exists, because the right side is even in ζ and has no term ζ⁻¹. Since (d/dζ)h_*(1/ζ) = -ζ⁻²(1-ζ²)b_S = h_*'(ζ), the odd function h_*(1/ζ)-h_*(ζ) is constant, so h_*(1/ζ) = h_*(ζ). Put

  H = h+h_*,  f(ζ) = ζ+e²(¾ζ+¼ζ⁻¹+H(ζ)).                                                           (1.10)

On S, 2iϖb = H(ζ)-H(1/ζ), and D_ζ(2iϖb) = h'(ζ)+(ζ-1/ζ)D_ζb_* = H'(ζ). So H is the function ph[b] of `proof.md`, Section 4.2, and f is its function f.

*The conditions.* Let U_K, ω_K, k_K be the Kerr functions in Weyl coordinates W = z_W+iY_W for M = e, a = je, written as functions of a_1 = z_W+iY_W, b_1 = z_W-iY_W, and ω_K = e²Y_W²α_K. For a_1, b_1 in a bounded set and a_1b_1 near 1 the functions U_K, α_K, k_K are holomorphic in (e,a_1,b_1) for small e. Put R_f = (f(ζ)-f(η))/(ζ-η). The boundary part of 𝓕(Ξ;μ) = 0 is, on S:

- (S1) χ = 0 and ζD_ζχ = ½μX(x);
- (S2) α and ζD_ζα are the value and ζD_ζ of R_f²α_K(f(ζ),f(η));
- (S3) u and ζD_ζu are the value and ζD_ζ of e⁻³[U_K(f(ζ),f(η))-eU_0(ρ)-e²U_1(ρ)];
- (S4) κ = e⁻²[k_K(f(ζ),f(η))+½ln f'(ζ)+½ln f'(η)]-½;
- (S5) 𝓕_12 := e⁻³σ_e[τ̂/F-1-e⁴Fyα²τ̂/R²]-yX²/(mR²) = 0.

(S5) is p = 0, written with s = 0 and ∂_rχ = μX inserted. This is allowed because of (S1), and it is needed: the uninserted formula contains B(yχ)/e, whose derivative with respect to χ on S is of size 1/e. In this text χ = 0 and b_* = 0 on S are built into the space of unknowns.

By Lemma 4.2 of `proof.md`, (1.9), and the direct computation of ζD_ζ[½ρ^{-3/2}(ηH(ζ)+ζH(η))] at ρ = 1:

  (S2) α = -2j+μ(..), ζD_ζα = 3j+μ(..);  (S4) κ = ½(H'(ζ)+H'(1/ζ))+μ(..);  (S5) 𝓕_12 = τ-2u-xX²+μ(..);
  (S3) u = ½(ζ⁻¹H(ζ)+ζH(1/ζ))+(fixed)+μ(..), ζD_ζu = ½H'(ζ)-¾ζ⁻¹H(ζ)-¼ζH(1/ζ)+(fixed)+μ(..).        (1.11)

**Lemma 1.1.** Let |ζ| run over [c_0',1] with a fixed c_0' > 0, η = 1/ζ, and let H, H' and the other arguments be bounded. For μ < μ_1 (depending on c_0' and the bounds) the terms μ(..) are μ times bounded holomorphic functions of μ and of H(ζ), H(1/ζ); in the two ζD_ζ-conditions also of H'(ζ), but not of H'(1/ζ); in (S4) also of H'(ζ), H'(1/ζ); in (S5) of the values of u, α, b, κ, X, τ. The variation of the terms in (S2), (S3) for a variation Ḣ of H is ≤ Cμ(|Ḣ(ζ)|+|Ḣ(1/ζ)|+|Ḣ'(ζ)|) for |ζ∓1| ≥ ½, and ≤ Cμ sup(|Ḣ|+|Ḣ'|) over |ζ∓1| = ½ for |ζ∓1| ≤ ½.

*Proof.* Lemma 4.2 gives that the differences are holomorphic in μ and vanish at μ = 0. The dependence follows from the form of (S2) to (S5): D_ζ of a function of (f(ζ),f(η)) contains f'(ζ), and not f'(η). With |ζ| ≥ c_0', a_1b_1 = 1+O(e²) uniformly, so all roots and denominators stay near 1. The only denominators that vanish are those of R_f and of D_ζR_f = [f'(ζ)-R_f]/(ζ-η), at ζ = ±1. By Taylor's formula R_f = f'(ζ)+O(ζ-η), so both quotients are holomorphic near ζ = ±1, and so are their variations. The maximum principle on the discs |ζ∓1| ≤ ½ bounds them by their values on the circles. QED

### 1.4 The unknown
From now on Ξ = (χ,α,b_*,κ,u; L,B; h; X; τ), and 𝐅(Ξ;μ) denotes the list of 𝓕_1,...,𝓕_5 and of the residuals "left minus right side" in (S1) to (S5). 𝐅(Ξ_0;0) = 0, with b_* = 0 and h = h_0 for Ξ_0. As the fields of Ξ_0 are polynomials in y with entire coefficients and its laws are linear, this identity holds at all complex points.

A constant C_a does not depend on ϵ, ι, K_0 of Section 2. C_ϵ may depend on ϵ, ι but not on K_0. C may depend on all of them, but never on K, on the admissible pair, or on μ. (Every constant may depend on j.)

## 2. Geometry

### 2.1 The profile
Let E(ρ) = ρ²χ_0(ρ) = Aρ²G(ρ).

**Lemma 2.1.** On (0,1), E > 0. E has exactly one critical point ρ_* there; it increases before and decreases after it, and E''(ρ_*) < 0. Put E_* = E(ρ_*), k_0 = -E''(ρ_*)/(2E_*). Then ρ_* = 0.43237..., E_*/A = 0.47600..., G(0) = 12.6048..., k_0 = 8.506..., and with ρ_2 := 0.19: χ_0(ρ)ρ_2² ≤ 0.96E_* for 0 ≤ ρ ≤ ρ_2.

*Proof.* Put X = λr, for this proof only. From E = A(r⁴-r³j_1(X)/j_1(λ)) and (r³j_1(X))' = λr³(j_1/X+j_0), dE/dr = Ar³Φ with Φ = 4+(λ/|j_1(λ)|)(j_1/X+j_0). G(1) = G'(1) = 0 gives Φ = 0 at r = 1, and Φ > 0 at r = 0. Next, d/dX(j_1/X+j_0) = -m, m = j_2/X+j_1, and m' = j_0-j_1/X-4j_2/X². Let X_1 = 4.4934... be the first zero of j_1. On (0,X_1], m > 0. On (X_1,λ): j_0' = -j_1 > 0, so j_0 ≤ j_0(λ) = 3j_1(λ)/λ = -0.0861... (from j_2(λ) = 0); |j_1|/X ≤ 0.17/4.49 < 0.04; j_2 > 0. So m' < 0 there, and m(λ) = j_1(λ) < 0. So m has exactly one zero, Φ first decreases strictly and then increases strictly to 0 at r = 1. So Φ has exactly one zero in (0,1), and it crosses it downwards with Φ' < 0. The numbers come from the closed formula. G decreases, and G(0)ρ_2² = 12.6049·0.0361 = 0.4551 < 0.96·0.4760. QED

### 2.2 Constants and domains
Fix ρ_1 = 0.15, ρ_2 = 0.19. The other constants are chosen in this order: ϵ ≤ 1/800, small compared with all 1/C_a; ι > 0 small depending on ϵ; a threshold γ_1^* depending on ϵ, ι; K_0 large; γ_0 small depending on K_0; μ_0 last. K runs over [0.9K_0,2K_0], and

  c(K) = ½(E_*/K)^{1/2}, so 4Kc(K)² = E_*;  c_i(K) = (1+iϵ)c(K), i = 1,2,3.                        (2.1)

c is small and decreases in K.

*The set of ρ.* 𝒲 = [0,1] ∪ 𝒩, where 𝒩 = {ρ : ||ρ|-ρ_*| ≤ 24ϵ, |arg ρ| ≤ ι w(|ρ|)}, w(t) = min(1,(24ϵ-|t-ρ_*|)/(8ϵ)). So 𝒩 is a thin complex neighbourhood of a real interval around ρ_*. Its moduli lie in [0.40,0.47], and w = 1 for ||ρ|-ρ_*| ≤ 16ϵ.

*The core.* Core_i(K) = {(ζ,η) : ρ ∈ 𝒲, |ζ| and |η| < max(|ρ|,ρ_2)/c_i(K)}. For |ρ| ≥ ρ_2 this says |ζ|, |η| > c_i(K). The closed real ball lies in every core. At fixed ρ the core is, in the variable y = (2ρ-ζ²-ρ²/ζ²)/4, the inside of an ellipse with foci 0 and ρ, which contains the disc |y| ≤ 2.

*The function Σ.* For a function χ near χ_0 and s = yχ let

  Σ(ζ,ρ) = -4ζ²s = (ρ-ζ²)²χ.                                                                      (2.2)

For small ζ it is close to E(ρ). Suppose ρ_c(ζ) is a zero of ∂_ρΣ(ζ,.) near ρ_*. Put

  Σ_c(ζ) = Σ(ζ,ρ_c(ζ)), σ(ζ) = -Σ_c/(4ζ²) (the value of s at (ζ,ρ_c(ζ))), δ(ζ) = δ_K(ζ) = log(K/|σ(ζ)|), ξ = ρ-ρ_c(ζ),
  A_K = {ζ : |ζ| < c_3(K), δ(ζ) > 0},
  N_K = {(ζ,ρ) : ζ ∈ A_K, ρ ∈ 𝒲, |ρ| ≥ ρ_1, |Im ξ| < (1/10)(|Re ξ|+δ(ζ)^{1/2})}.                    (2.3)

**The domain** is Dom(s,K) = Core_1(K) ∪ N_K ∪ (mirror image of N_K under ζ ↔ η). Here (ζ,ρ) stands for (ζ,η) with η = ρ/ζ. Further let

  Z(K) = {(ζ,η) ∈ Dom(s,K) : |ρ| ≥ ρ_1, |ζ| < 2c(K_0)} ∪ (mirror image).                          (2.4)

The bound 2c(K_0) does not depend on K, and c_3(K) < 2c(K_0). So N_K ⊂ Z(K), and Dom(s',K) ⊂ Dom(s,K_1) implies Z'(K) ⊂ Z(K_1). (Second derivatives will be controlled on Z(K). It would not be enough to control them on N_K, because N_{K'} is not contained in N_K for K' < K.)

**Definition (admissible pair).** (χ,K) is *γ-admissible* if for some K⁺ > K:
(A1) there is an even holomorphic function ρ_c with values in 𝒩 on a domain A⁺ = {R⁺(arg ζ) < |ζ| < 2c(K_0)}, with |ρ_c-ρ_*| ≤ ϵ/2, ∂_ρΣ(ζ,ρ_c(ζ)) = 0, δ_{K⁺} > 0 on A⁺ and δ_{K⁺} → 0 for |ζ| → R⁺;
(A2) χ is C¹-regular on Dom(s,K⁺) (Section 2.4), its second derivatives by D_ζ, D_η are continuous on Z(K⁺), and |χ-χ_0|, |D_ζ(χ-χ_0)|, |D_η(χ-χ_0)| ≤ γ on Dom(s,K), and the second derivatives of χ-χ_0 by D_ζ, D_η are ≤ γ on Z(K).

Put γ_1 = C_a(c(K_0)²+γ/c(2K_0)²), with C_a from (2.5). By the order of choice, γ_1 ≤ γ_1^* for all γ ≤ γ_0: first K_0 is taken so large that C_ac(K_0)² < γ_1^*/2, then γ_0 so small that C_aγ_0/c(2K_0)² < γ_1^*/2. All pairs below are γ_0-admissible.

**Lemma 2.2.** (a) On Z(K), 0.7c(K) ≤ |ζ| (or the same for |η| on the mirror image), and

  |Σ-E|, |∂_ρ(Σ-E)|, |∂_ρ²(Σ-E)|, |ζ∂_ζΣ|, |ζ∂_ζ∂_ρΣ| ≤ γ_1  (∂_ρ at fixed ζ, ∂_ζ at fixed ρ).       (2.5)

|ρ_c-ρ_*|, |ζρ_c'|, |Σ_c-E_*|, |ζΣ_c'| ≤ C_aγ_1 where δ_K > 0, and there δ = 2log(|ζ|/c)+O(γ_1), with radial derivative dδ/dlog|ζ| = 2+O(γ_1) and angular derivative O(γ_1). So A_K lies between a nearly circular curve near |ζ| = c, on which δ = 0, and the circle |ζ| = c_3. On A_K, 0 < δ < 7ϵ.
(b) |s| ≤ K(1-ϵ) on Core_1(K). On N_K, 1-|s|/K ≥ c_ϵ(δ(ζ)+|ξ|²) with c_ϵ > 0 independent of K_0.
(c) ζ² ↦ σ(ζ) is injective on A_K. The image σ(A_K) is the part of the disc |s| < K outside a nearly circular curve near |s| = K(1+3ϵ)⁻².
(d) If K' < K, then Dom(s,K') ⊂ Dom(s,K), and there is r > 0 with: (ζ,ρ) ∈ Dom(s,K'), |ζ̃/ζ-1| < r implies (ζ̃,ρ) ∈ Dom(s,K).

*Proof.* (a) In the core with |ρ| ≥ ρ_1, |ζ| = |ρ|/|η| > |ρ|c/max(|ρ|,ρ_2) ≥ 0.78c. On A_K, |Σ_c| < 4K|ζ|², while |Σ_c| ≥ ½E_* by |ρ_c-ρ_*| ≤ ϵ/2 and |χ-χ_0| ≤ γ; so |ζ|² ≥ c²/2. For χ = χ_0 the left sides of (2.5) are bounded by C_a|ζ|² ≤ C_ac(K_0)², since (ρ-ζ²)²χ_0(ρ)-E(ρ) is a polynomial in ζ² without constant term. The rest is (ρ-ζ²)²(χ-χ_0). By (1.5) a derivative ∂_ρ|_ζ or ζ∂_ζ|_ρ costs at most a factor C_a/c. This gives (2.5).
At ρ_c, 0 = ∂_ρΣ = E'(ρ_c)+O(γ_1), and E''(ρ_*) ≠ 0; so ρ_c-ρ_* = O(γ_1). Differentiating ∂_ρΣ(ζ,ρ_c(ζ)) = 0 gives ζρ_c' = -ζ∂_ζ∂_ρΣ/∂_ρ²Σ = O(γ_1). ζΣ_c' = ζ∂_ζΣ at ρ_c. By (2.1), δ = log(4K|ζ|²/|Σ_c|) = 2log(|ζ|/c)+log(E_*/|Σ_c|). So on each ray δ_K increases strictly where it is positive, and it is positive near |ζ| = 2c(K_0). So {δ_K > 0} is on each ray one interval that ends at 2c(K_0). On A_K, δ < 2log(1+3ϵ)+C_aγ_1 < 7ϵ.

(b) *Core.* Let |ζ| ≤ |η|. If |ρ| ≥ ρ_2, then |ζ| > c_1 and |ζ-η| ≤ |ρ|/|ζ|+|ζ| ≤ |ρ|/c_1+c_1, because t+|ρ|/t decreases for t < |ρ|^{1/2}. So |s| = |ζ-η|²|χ|/4 ≤ |ρ²χ|(1+C_ac²)/(4c_1²) = K(1+ϵ)⁻²(1+C_ac²)|ρ²χ|/E_*, and |ρ²χ| ≤ E_*(1+C_aι²)+γ, because E is real on real ρ. As (1+ϵ)⁻² ≤ 1-2ϵ+3ϵ², |s| ≤ K(1-ϵ) for ι², γ_1 small against ϵ. If |ρ| < ρ_2, then |ζ-η| ≤ ρ_2/c_1+c_1, and Lemma 2.1 gives |s| ≤ 0.97K.
*Collar.* |s|/K = e^{-δ}|Σ/Σ_c|. Let |ξ| ≤ 8ϵ. The segment from ρ_c to ρ lies in the slice of N_K at ζ, because {|Im ξ| < (|Re ξ|+δ^{1/2})/10} is star-shaped about 0, and {|arg ρ| ≤ ι} is convex and contains ρ_c. By Taylor's formula and (2.5), Σ/Σ_c = 1-k_0ξ²+O((|ξ|+γ_1)|ξ|²). As |Im ξ|² ≤ (|Re ξ|²+δ)/50, Re(k_0ξ²) ≥ k_0(1-1/50)|Re ξ|²-(k_0/50)δ, and k_0/50 < 0.18. With log|1+t| ≤ Re t+½|t|² it follows that log(|s|/K) ≤ -0.8δ-½k_0|Re ξ|² for small ϵ and γ_1. And δ+|ξ|² ≤ 2(δ+|Re ξ|²). For |ξ| ≥ 4ϵ, |ρ| differs from ρ_* by at least 3ϵ, so |E(ρ)| ≤ E_*(1-c_ϵ) by Lemma 2.1 if ι is small, and |Σ/Σ_c| ≤ 1-c_ϵ/2 for small γ_1.
(c) With Z = ζ², 1/σ = -4Z/Σ_c, and d(1/σ)/dZ = -(4/E_*)(1+O(γ_1)). Two points of the annular region ζ² ∈ A_K² are joined in it by a path of length ≤ 2|Z_1-Z_2|. So the map is injective. |σ| = Ke^{-δ}.
(d) Core_1(K') ⊂ Core_1(K) with room, since c(K') > c(K). Let ζ ∈ A_{K'}, (ζ,ρ) ∈ N_{K'}. If |ζ| ≥ c_3(K), the point lies in Core_1(K). Otherwise δ_K = δ_{K'}+log(K/K') > 0, so ζ ∈ A_K, and δ_K^{1/2}-δ_{K'}^{1/2} ≥ ½log(K/K') because δ_K < 1. So the sector condition holds for K with room. ρ_c and δ are continuous in log ζ, so a small change of ζ is allowed. QED

### 2.3 Paths of integration
Let (ζ,ρ) ∈ N_K. A *V-path* has ζ fixed; ρ' runs from ρ_1 to ρ, or from 1 to ρ, inside the slice {ρ' : (ζ,ρ') ∈ N_K}. An *H-path* has η fixed, ζ' = ρ'/η, and |ρ'| increases until |ζ'| = c_3(K) or ρ' = 1.

**Lemma 2.3.** (a) The base points (ζ,ρ_1), ζ ∈ A_K, lie in Core_2(K). V-paths of length ≤ 2 exist, and for p ∈ [1,5]

  ∫_V(δ+|ξ'|²)^{-p}|dρ'| ≤ C_ϵδ^{-p+1/2}.                                                          (2.6)

If the path starts at ρ_1 and Re ξ ≤ 0, or starts at 1 and Re ξ ≥ 0, the bound C_ϵ(δ+|ξ|²)^{-p+1/2} holds.
(b) H-paths exist. With u = log|ρ'/ρ| ≤ 4ϵ they stay in N_K, |dζ'| ≤ 2|ζ'|du, and

  δ(ζ') ≥ δ(ζ)+u,  δ(ζ')+|ξ'|² ≥ c_ϵ(δ(ζ)+|ξ|²+u).                                                 (2.7)

They end in Core_2(K) or on S. If they end on S, then ζ' = ζ/ρ = 1/η.
(c) For (ζ,ρ) ∈ N_K either |ζ/ρ| ≥ c_3(K), or ζ/ρ ∈ A_K and δ(ζ/ρ) ≥ δ(ζ).

*Proof.* (a) |η| = ρ_1/|ζ| ≤ 0.15/(c(1-C_aγ_1)) < 0.19/c_2. This is the first statement. By Lemma 2.2(a), |arg ρ_c| ≤ C_aγ_1 < ι/2. So the slice contains the segment ρ = ρ_c+ξ, ξ ∈ [-8ϵ,8ϵ] real. It contains the real ρ ∈ [ρ_1,1] with |ρ-ρ_*| ≥ 4ϵ, since there |Im ξ| ≤ C_aγ_1. And for |Re ξ| ≥ ϵ it contains all ρ ∈ 𝒲 with |ρ| ≥ ρ_1, since |Im ξ| ≤ ι+C_aγ_1 < ϵ/10.
Path from ρ_1: real ρ' up to ρ_*-6ϵ, a short vertical segment to the line of real ξ', then real ξ'. If |Re ξ| ≤ 8ϵ, go to Re ξ' = Re ξ and then vertically to ξ; the vertical segment lies in the sector |arg ρ| ≤ ι and satisfies (2.3). If Re ξ > 8ϵ, leave the line at Re ξ' = 6ϵ, return to real ρ', go to |ρ| and finish with an arc |ρ'| = |ρ|; for Re ξ < -8ϵ real ρ' and an arc are enough. Paths from 1 are the mirror images.
On the line of real ξ', ∫(δ+ξ'²)^{-p}dξ' ≤ C_aδ^{-p+1/2}, and ∫_{|t|}^∞(δ+ξ'²)^{-p}dξ' ≤ C_a(δ+t²)^{-p+1/2}. On the last vertical segment |ξ'| ≥ |Re ξ| and the length is ≤ (|Re ξ|+δ^{1/2})/10. All other pieces have |ξ'| ≥ ϵ and contribute at most C_ϵ. In the second case |ξ'| ≥ ½|Re ξ| on the whole path, and δ+|ξ|² ≤ 2(δ+|Re ξ|²).
(b) Put ρ'(u) = |ρ|e^u exp(±i(|arg ρ|-ιu/(4ϵ))_+), with the sign of arg ρ. As |ρ| ≤ ½ on 𝒩, w(|ρ|e^u) ≥ w(|ρ|)-u/(8ϵ), while |arg ρ'| decreases at the rate ι/(4ϵ); so ρ' stays in 𝒲. By Lemma 2.2(a), |ζ| ≥ c(1-C_aγ_1), so u ≤ 4ϵ as long as |ζ'| ≤ c_3. The direction of ζ' turns at the rate ≤ ι/(4ϵ), so δ grows at the rate 2+O(γ_1(1+ι/ϵ)) ≥ 1. For real ρ > 0.47, ρ' is real, Re ξ' > 0.03, and (2.3) holds trivially. For |ρ| ≤ ½,

  |Im ξ'| ≤ |Im ξ|+C_a(ι/ϵ+γ_1)u,  |Re ξ'| ≥ |Re ξ|-u,  (δ+u)^{1/2}-δ^{1/2} ≥ u/(2(11ϵ)^{1/2}) ≥ 3u,

the last one because δ+u ≤ 11ϵ ≤ 1/36. So (|Re ξ'|+δ(ζ')^{1/2})/10-|Im ξ'| > (2/10-C_a(ι/ϵ+γ_1))u ≥ 0 for ι small against ϵ.
Second part of (2.7): |ξ'| ≥ |ξ|-2u. If u ≤ |ξ|/4, then |ξ'| ≥ |ξ|/2. If u > |ξ|/4, then u ≥ c_a|ξ|². In both cases use δ(ζ') ≥ δ(ζ)+u.
End point with |ζ'| = c_3: |η| = |ρ'|/c_3 < max(|ρ'|,ρ_2)/c_2, so it is in Core_2(K).
(c) If |ρ| ≤ ½, |ζ/ρ| ≥ 2|ζ| > c_3. If |ρ| > ½, ρ is real, and δ increases along rays. QED

### 2.4 Regular functions
Functions on Dom(s,K) are regarded as functions of (ρ,y). f is *regular* if it is continuous, holomorphic in y at each fixed ρ ∈ 𝒲, and holomorphic in (ρ,y) for ρ in the interior of 𝒩. It is *C¹-regular* if also f_ρ (derivative along 𝒲 at fixed y) and f_y exist and are continuous. Then D_ζf, D_ηf are continuous by (1.6), and f_ρ is holomorphic in y as a locally uniform limit of difference quotients. For a C¹-regular f and a regular g, *Lap_nf = g* means: f_ρ has a continuous derivative f_ρρ for ρ ≠ 0, and the second form of (1.7) holds. Away from ζ = η this is the same as (1.8), with D_ζf̂ continuously differentiable in η at fixed ζ. Let

  ‖f‖_{C¹(Core_i)} = sup over Core_i(K) of |f|, |D_ζf|, |D_ηf|.

**Lemma 2.4.** If f is C¹-regular, then |f_ρ|, |f_y|, |f^♭|, |∇f.∇g|, |yf^♭|, |r∂_rf| on Core_i(K) are bounded by C‖f‖_{C¹(Core_i)} (times ‖g‖ for ∇f.∇g).

*Proof.* f_ρ and f^♭ are holomorphic in y on the slice of Core_i at fixed ρ, an ellipse. On its boundary one of |ζ|, |η| is R_ρ := max(|ρ|,ρ_2)/c_i, the other is |ρ|/R_ρ ≤ c_i. So |ζ±η| ≥ R_ρ/2 ≥ 1 there, and (1.6) bounds f_ρ and f^♭. The maximum principle gives the bound inside. (Use slightly smaller ellipses, since the core is open.) f_y = ½f^♭-f_ρ. The other expressions are bounded by (1.5), (1.6) directly. QED

**Lemma 2.5 (approximation).** Let g be regular on Dom(s,K) and K' < K. Then g is a uniform limit on Dom(s,K') of polynomials Σ_{i≤m}a_i(ρ)y^i, with a_i continuous on 𝒲 and holomorphic in the interior of 𝒩.

*Proof.* *Claim:* there is r_0 > 0 such that for (ρ,y) in the closure 𝒬 of Dom(s,K') and t ∈ [0,1] all (ρ,y') with |y'-ty| < r_0 lie in Dom(s,K). For the core this holds because the slices are ellipses that contain y = 0. In N_{K'}, dlog y/dlog ζ at fixed ρ is 2(ζ+η)/(ζ-η) = -2+O(c²). So if t decreases, |ζ| grows at the rate ≥ ⅓ in log(1/t), arg ζ changes at the rate O(c²), δ grows at the rate ≥ ½, and ρ_c changes at the rate O(γ_1). As in Lemma 2.3(b) the sector condition is kept until |ζ| ≥ c_1(K), and from then on the point is in the core. Lemma 2.2(d) gives the room.
Let m be a finite complex measure on 𝒬 that annihilates all polynomials of the stated kind. The function t ↦ ∫g(ρ,ty)dm is holomorphic in a neighbourhood of [0,1] by the claim. For small |t| it equals Σt^i∫y^ia_i(ρ)dm = 0, with a_i(ρ) = ∂_y^ig(ρ,0)/i!. So it vanishes at t = 1, that is ∫g dm = 0. The theorem of Hahn and Banach gives the statement. QED

*Boundary data.* Let 𝒳_K be the set of all x(ζ) with ζ ∈ A_K or c_3 ≤ |ζ| ≤ 1. It is a simply connected domain that contains [0,1]. **Bdry_q** is the Banach space of holomorphic d on 𝒳_K with the norm

  ‖d‖ = max( sup_{A_K}δ(ζ)^q|d(x(ζ))|, sup_{c_1≤|ζ|≤1}|d(x(ζ))| ).

By Runge's theorem polynomials approximate d uniformly on 𝒳_{K'}, K' < K.

## 3. The Dirichlet problem on Dom(s,K)

**Sources.** Let q ∈ [5/4,4] and let g be regular on Dom(s,K). ‖g‖_{Src_q} is the infimum of all Q with |g| ≤ Q on Core_1(K) and, on N_K, g = g_1+g_2+D_ηg_3 with

  |g_1| ≤ Q(δ+|ξ|²)^{-q-1/2}, |g_2| ≤ Qδ^{-q}, |g_3| ≤ Qδ^{-q}.                                   (3.1)

The g_i are functions on N_K that are continuous on each slice ζ = const and holomorphic in ρ in the interior of the slice where ρ is complex; g_3 has a continuous derivative D_ηg_3 = ζ∂_ρg_3 along the slice. No regularity in ζ is asked of the pieces. On the mirror image the mirrored statement holds by symmetry. Src_q is the space of all g with finite norm. Three remarks.
(R1) ‖g‖_{Src_q} ≤ sup|g|: take g_2 = g and use δ < 1.
(R2) If K' < K, the norm formed with K' is not larger than the norm formed with K. In fact, if ζ ∈ A_{K'} and |ζ| < c_3(K), then δ_{K'} < δ_K. If |ζ| ≥ c_3(K), the whole slice lies in Core_1(K), and one takes g_2 = g. The same holds for Bdry_q.
(R3) If c' is a function on N_K with |c'|, |D_ηc'| ≤ 1, then c'D_ηg_3 = D_η(c'g_3)-(D_ηc')g_3 is again of the form (3.1).

**Theorem 3.1.** Let n ∈ {2,3,4,5} and Λ = 0, or n = 5 and Λ = λ². Let g ∈ Src_q, d ∈ Bdry_q (d = 0 if n = 2), q ∈ [5/4,4]. Then the solution of Lap_nf+Λf = g in the ball, f = d on S, that is even in z, extends to a C¹-regular function on Dom(s,K), the equation holds there, and with Q = ‖g‖+‖d‖

  ‖f‖_{C¹(Core_1)} ≤ CQ;  on N_K: |D_ζf| ≤ CQδ^{-q}, |f| ≤ CQδ^{-q+1}+C‖d‖δ^{-q}.                  (3.2)

(g and d are functions of (ρ,y), so they are even in z, and the solution is sought in the class of functions of (ϖ,z) that are even in z. For Λ = λ², n = 5 this matters: r⁻¹j_2(λr)P_2'(cos θ) solves the homogeneous equation and vanishes on S, but it is odd in z. In the even class only the functions r⁻¹j_l(λr)P_l'(cos θ) with odd l occur, and j_l(λ) ≠ 0 for them. So the solution is unique there.)

**Lemma 3.2 (core).** Let g = Σ_{i≤m}a_i(ρ)y^i as in Lemma 2.5, d a polynomial in x, |g| ≤ Q on Core_1(K), |d| ≤ Q for c_1 ≤ |ζ| ≤ 1. Then f is a polynomial in y with coefficients in C¹(𝒲) ∩ C²(𝒲\{0}), holomorphic in the interior of 𝒩, and ‖f‖_{C¹(Core_2)} ≤ CQ.

*Proof.* Let H_l(ζ,η) be the zonal harmonic polynomial of degree l in Rⁿ with H_l(1,1) = 1. H_l is a multiple of ρ^{l/2}C_l^{(ν')}(cos θ), ν' = (n-2)/2, and C_l^{(ν')}(cos θ) = Σ_k(ν')_k(ν')_{l-k}/(k!(l-k)!)·cos((l-2k)θ) (DLMF, 18.5.11), where (ν')_k is the rising factorial. So H_l = Σ_kc_kζ^{l-k}η^k with c_k ≥ 0 and Σc_k = 1 (n = 2: ½(ζ^l+η^l)). So |H_l| ≤ max(|ζ|,|η|)^l and |D_ζH_l|, |D_ηH_l| ≤ l max(|ζ|,|η|)^{l-1}. Only even l occur.
Fix ρ ≠ 0 and put t = ζρ^{-1/2}. Then H_l = ρ^{l/2}Y_l(t), Y_l(t) = H_l(t,1/t). g is holomorphic in 1/R < |t| < R, R = max(|ρ|,ρ_2)/(c_1|ρ|^{1/2}) ≥ 2. So its Laurent coefficients are ≤ QR^{-|k|}. As t^k+t^{-k} is a polynomial of degree |k| in cos θ on |t| = 1, only |k| ≥ l contribute to the coefficient g_l(ρ) of Y_l in g. So |g_l| ≤ Cl^mQR^{-l} for some m. In the same way d = Σd_lY_l with |d_l| ≤ Cl^mQc_1^l.
Write f = ΣH_lφ_l(ρ). Then 4ρφ_l''+(4l+2n)φ_l'+Λφ_l = ρ^{-l/2}g_l, that is

  φ_l'(ρ) = ¼ρ^{-l-n/2}∫_0^ρt^{l+n/2-1}(t^{-l/2}g_l(t)-Λφ_l(t))dt, φ_l(ρ) = d_l-∫_ρ^1φ_l'.           (3.3)

(The paths are real, followed by an arc |t| = |ρ|.) For polynomial data the sums are finite, ρ^{-l/2}g_l is continuous, and the first statement follows. Let V_l(ρ) = (c_1/max(|ρ|,ρ_2))^l.
*Λ = 0.* |t|^{l/2}|g_l(t)| ≤ Cl^mQ(c_1|t|/max(|t|,ρ_2))^l, and this is nondecreasing in |t|. So |φ_l'| ≤ Cl^mQV_l. V_l is nonincreasing in |ρ| and ≥ c_1^l, so |φ_l| ≤ Cl^mQV_l. On Core_2, |H_l| ≤ (max(|ρ|,ρ_2)/c_2)^l. So the series for f, D_ζf, D_ηf are dominated by CQΣl^{m+1}((1+ϵ)/(1+2ϵ))^l.
*Λ = λ², n = 5.* The term with Λ maps functions with |φ| ≤ V_l to functions ≤ (C/l)V_l: for |ρ| ≤ ρ_2 the inner integral gains 1/(l+n/2); for |ρ| ≥ ρ_2, t^lV_l(t) is constant and ∫_{|ρ|}^1V_l ≤ V_l(ρ)/(l-1). So for l ≥ l_0 the same bounds hold with a larger C, and l_0 does not depend on K. For the finitely many even l < l_0 the radial Dirichlet problem is uniquely solvable by Lemma 6.1 of `proof.md`, and V_l is comparable with c_1^l. QED

*Proof of Theorem 3.1. Step 1: polynomial data* as in Lemma 3.2. Then f is C¹-regular and bounded on Dom(s,K). Let f̂ = (η-ζ)^νf, P = D_ζf̂. On N_K, C_a⁻¹/c ≤ |η-ζ| ≤ C_a/c and |V_ν| ≤ C_a. (For half-integer ν the root changes sign along a loop around ζ = 0. This does not matter, since only absolute values are used.) Integrate (1.8) along V-paths and P along H-paths; along an H-path df̂ = Pdζ', also where ρ is only real:

  P(ζ,ρ) = P(ζ,ρ_1)+∫_V(¼(η-ζ)^νg-V_νf̂)dη',  f̂(ζ,η) = f̂(end)-∫_HP dζ',  dη' = dρ'/ζ.              (3.4)

*(i) N_K.* By Lemma 3.2 |P(ζ,ρ_1)| ≤ CQ. By (2.6) with p = q+½ the piece g_1 contributes ≤ CQδ^{-q}; the piece g_2 also. For D_ηg_3 integrate by parts at fixed ζ: ∫(η-ζ)^νD_ηg_3dη' = [(η-ζ)^νg_3]-ν∫(η-ζ)^{ν-1}g_3dη'; this is ≤ CQδ^{-q}. Let M_f = sup_{N_K}δ^q|f̂|, a finite number. δ is constant on V-paths, and 1/|ζ| ≤ C_a/c, so

  |P| ≤ CQδ^{-q}+(C_a/c)M_fδ^{-q}.

At the end of the H-path |f̂| ≤ CQ in Core_2, or |f̂| ≤ C‖d‖δ(ζ/ρ)^{-q} ≤ C‖d‖δ(ζ)^{-q} on S, by Lemma 2.3(c). δ does not decrease on the path, and ∫_H|dζ'| ≤ C_aϵc. So M_f ≤ CQ+C_aϵM_f. The factors 1/c and c cancel, so this C_a does not depend on ϵ, ι, K_0, and ϵ was chosen so small that C_aϵ ≤ ½. So M_f ≤ CQ and |P| ≤ CQδ^{-q}. Once more by (3.4) and (2.7), |f̂| ≤ CQ+C‖d‖δ^{-q}+CQ∫_0^{4ϵ}(δ+u)^{-q}du ≤ CQδ^{-q+1}+C‖d‖δ^{-q}. As D_ζf = (η-ζ)^{-ν}(P+ν(η-ζ)⁻¹f̂), this is (3.2) on N_K.
*(ii) Core_1, |ρ| ≥ ρ_2.* By Lemma 3.2 and symmetry it is enough to consider c_1 < |ζ| ≤ c_2. Such a point lies in N_K with δ ≥ ϵ, because |Im ξ| ≤ ι+C_aγ_1 < ϵ^{1/2}/10. So |f|, |D_ζf| ≤ CQ by (i). For D_η integrate D_ζ(D_ηf̂) = ¼(η-ζ)^νg-V_νf̂, |g| ≤ Q, along the H-path. It stays in Core_1. At its end D_ηf̂ is bounded by Lemma 3.2, or on S by ηD_ηf = ζD_ζf-ζ(d/dζ)d(x(ζ)) and Cauchy's estimate for d.
*(iii) Core_1, |ρ| < ρ_2.* Here ρ is real. Consider the set 𝒰 of points with ρ ≤ ρ_2, |ζ| < |η|, ρ_2/c_2 ≤ |η| < ρ_2/c_1. From a point of 𝒰 go with ζ fixed and η' = tη, t < 1 real, to |η'| = ρ_2/c_2. This stays in 𝒰 or ends in the closure of Core_2, and has length ≤ C_aϵ/c. Or go with η fixed and ζ' = ρ'/η, ρ' real and increasing to ρ_2. There |ζ'| = ρ_2/|η| > c_1, so (ii) applies at the end; the length is ≤ C_ac. As in (i), the supremum M of |f̂| on 𝒰 satisfies M ≤ CQ+(C_aϵ/c)(C_ac)M. So f, D_ζf ≤ CQ on 𝒰, and D_ηf̂ follows as in (ii). This proves (3.2) for polynomial data.

*Step 2: general data.* Let K' < K. By Lemma 2.5 choose polynomials g_i → g uniformly on Dom(s,K') and d_i → d uniformly on 𝒳_{K'}. By (R1) and Step 1 for K', the solutions f_i converge in C¹(Core_1(K')), and f_i, D_ζf_i converge on N_{K'}, locally uniformly. By ηD_ηf_i = ζD_ζf_i-ζ∂_ζ|_ρf_i and Cauchy's estimate in ζ at fixed ρ (Lemma 2.2(d)), D_ηf_i converges on Dom(s,K''), K'' < K'. So the limit f is C¹-regular on Dom(s,K''), and it is the Dirichlet solution on the ball. All y-derivatives of f_i and of ∂_ρf_i converge locally uniformly, so by (1.7) ∂_ρ²f_i converges for ρ ≠ 0, and the equation holds. By (R1), ‖g_i‖ ≤ ‖g‖+sup|g_i-g|, with norms for K', and by (R2) ‖g‖ for K' is at most ‖g‖ for K. So (3.2) holds on Dom(s,K'') with δ = δ_{K'}. All domains were defined with strict inequalities, so Dom(s,K) is the union of the Dom(s,K''). Let K', K'' → K. QED

**Remark 3.3 (second derivatives).** On Z(K), D_ζD_ηf follows from f, D_ζf, D_ηf and g by (1.7), and (1.5) gives

  D_ζ²f = ∂_ζ|_ρ(D_ζf)+(η/ζ)D_ηD_ζf,  D_η²f = (ζ/η)(D_ζD_ηf-∂_ζ|_ρ(D_ηf)).

So on Z(K'), K' < K, second derivatives are bounded by Cauchy's estimate in ζ at fixed ρ.

**Lemma 3.4 (n = 2, rough data).** Let q > 0 and d ∈ Bdry_{q+1}. The solution of Lap_2f = 0, f = d on S, is f = Φ(ζ)+Φ(η) with Φ even and holomorphic. |Φ| ≤ C‖d‖ at both arguments on Core_1(K). On N_K, |Φ(ζ)| ≤ C‖d‖, |Φ(η)| ≤ C‖d‖δ(ζ)^{-q-1}, and Φ(η) = D_ηΨ(η) with |Ψ(η)| ≤ C‖d‖δ(ζ)^{-q}. So f ∈ Src_q and ‖f‖_{Src_q} ≤ C‖d‖.

*Proof.* d = Σ_kd_kζ^{2k} with d_{-k} = d_k, for all ζ such that ζ or 1/ζ lies in A_K or in c_3 ≤ |ζ| ≤ 1. Put Φ(t) = ½d_0+Σ_{k>0}d_kt^{2k}. For |η| ≥ 1, Φ(η) = d(x(1/η))-½d_0-Σ_{k>0}d_kη^{-2k}, and the last sum is ≤ C‖d‖. At a point of N_K, 1/η = ζ/ρ; use Lemma 2.3(c). Let Ψ(η) = ∫_0^ηΦ along the ray. δ(1/η') grows at a rate ≥ 1 in log(1/|η'|), and ∫_0^∞(δ+u)^{-q-1}du = δ^{-q}/q. QED

## 4. The overdetermined problem for the two laws

In this section a is an exponent.

### 4.1 Statement
For a > 0 let H_a be the Banach space of holomorphic functions on |s| < K with ‖g‖_a = sup|g(s)|(1-|s|/K)^a < ∞. For (β,ℓ) ∈ H_{a+1} x H_a put ‖(β,ℓ)‖ = ‖β‖_{a+1}+‖ℓ‖_a. β is the variation of B', and sℓ(s) is the variation of L. Let

  g_β = β(s)-λχ(2ℓ+sℓ')(s)  ( = β(s)-λy⁻¹(s·sℓ)'(s) ),                                             (4.1)

and let χ̇, α̇ be the solutions, both zero on S, of

  Lap_5χ̇+λ²χ̇ = g_β,  Lap_5α̇ = 12(λχ̇+χℓ(s)).                                                        (4.2)

Define Mom_s(β,ℓ) = (m_1,m_2) with m_1 = ζD_ζχ̇|_S, m_2 = ζD_ζα̇|_S. These are functions of x (Section 1.3). By Lemma 2.2(b), g_β ∈ Src_{a+1/2} and χℓ(s) ∈ Src_{a-1/2}. So by Theorem 3.1, on N_K,

  |χ̇| ≤ C‖(β,ℓ)‖δ^{-a+1/2}, |D_ζχ̇| ≤ C‖(β,ℓ)‖δ^{-a-1/2}, |α̇| ≤ C‖(β,ℓ)‖δ^{-a+3/2}, |D_ζα̇| ≤ C‖(β,ℓ)‖δ^{-a+1/2},     (4.3)

and Mom_s maps H_{a+1} x H_a boundedly to Bdry_{a+1/2} x Bdry_{a-1/2}. This needs a ≥ 7/4 and a ≤ 3.

**Theorem 4.1.** Let a ∈ [2,9/4]. If K_0 is large and γ_0 is small, then for every γ_0-admissible pair (χ,K), K ∈ [K_0,2K_0], Mom_s is an isomorphism, and the norm of its inverse is bounded by a constant that does not depend on (χ,K).

This is (T4) for infinitely many harmonics and for all s near s_0. The exponents show what happens: the inverse costs ½ in the weight, that is half a derivative.

### 4.2 The principal part
For g ∈ H_q, q > ½, let (𝒥g)(s) = ∫_{-1}^1g(s(1-t²))dt.

**Lemma 4.2.** 𝒥 : H_q → H_{q-1/2} is an isomorphism for q > 1. The norms of 𝒥 and 𝒥⁻¹ do not depend on K.

*Proof.* Let K = 1; 𝒥 commutes with dilations. ∫_{-1}^1(1-|s|(1-t²))^{-q}dt ≤ C(1-|s|)^{-q+1/2} for q > ½. Let (𝓘g)(s) = ∫_0^1g(us)u^{-1/2}(1-u)^{-1/2}du. For q-½ > ½ it maps H_{q-1/2} to H_{q-1}. On powers, 𝒥sⁿ = π^{1/2}Γ(n+1)/Γ(n+3/2)sⁿ and 𝓘sⁿ = π^{1/2}Γ(n+½)/Γ(n+1)sⁿ, with product π/(n+½). So 𝒥⁻¹ = π⁻¹(s d/ds+½)𝓘, and d/ds maps H_{q-1} to H_q by Cauchy's estimate. QED

**Lemma 4.3 (saddle point).** Let g ∈ H_q, 1 < q ≤ 4, and let k(ζ,ρ) be continuous on the slices of N_K, holomorphic in ρ where ρ is complex, with |k|, |∂_ρk| ≤ C'. Let Γ(ζ) = -∂_ρ²Σ(ζ,ρ_c)/(2Σ_c). For ζ ∈ A_K and the V-path from ρ_1 to 1

  ∫_Vk g(s)dρ = k(ζ,ρ_c)Γ(ζ)^{-1/2}(𝒥g)(σ(ζ))+err,
  |err| ≤ C_ϵC'[ ‖g‖_q(δ^{-q+1}+γ_1δ^{-q+1/2})+sup_{|s|≤K(1-c_ϵ)}|g| ].                              (4.4)

For a fixed admissible pair the term with γ_1 can be replaced by C''‖g‖_qδ^{-q+1}, with C'' depending on the pair.

*Proof.* On the parts of the path with |ξ| ≥ 4ϵ, |s| ≤ K(1-c_ϵ) by Lemma 2.2(b). They give the last term. For real |ξ| ≤ 4ϵ write Σ/Σ_c = 1-t², t = ξΓ(ξ)^{1/2}, Γ(ξ) = -Σ_c⁻¹∫_0^1(1-u)∂_ρ²Σ(ζ,ρ_c+uξ)du; Γ(0) = Γ(ζ). By (2.5), ∂_ρ²Σ varies on |ρ-ρ_c| ≤ |ξ| by at most C_a(|ξ|+γ_1). So Γ(ξ)-Γ(0) and ξΓ'(ξ) = -∂_ρΣ/(ξΣ_c)-2Γ(ξ) are O(|ξ|+γ_1), and dξ/dt = Γ(0)^{-1/2}+O(|ξ|+γ_1). Replace k dξ/dt by its value at ξ = 0. The error is at most C_ϵC'‖g‖_q∫(|ξ|+γ_1)(δ+ξ²)^{-q}dξ.
What remains is k(ζ,ρ_c)Γ^{-1/2}∫g(σ(1-t²))dt over the image of [-4ϵ,4ϵ], a curve through 0 whose tangent makes an angle O(ϵ+γ_1) with the real axis. In the narrow double sector around the real axis that contains it, |t| < 1 and |1-t²| ≤ 1, so g(σ(1-t²)) is holomorphic there. Deform the curve to a real interval and extend this to [-1,1]. The added pieces have |t| ≥ c_ϵ, so |s| ≤ K(1-c_ϵ) on them.
For a fixed admissible pair, χ is regular on the larger set Dom(s,K⁺). So for real |ξ| ≤ 4ϵ and ζ ∈ A_K, Σ is holomorphic in ρ in a disc of fixed radius, ∂_ρ³Σ is bounded, and the variation of ∂_ρ²Σ is ≤ C''|ξ|. QED

*A formula for the data on S.* Let Lap_5f+Λf = g, f = 0 on S; ν = 3/2, f̂ = (η-ζ)^{3/2}f, η-ζ = (ρ-ζ²)/ζ. On S, f̂ = 0 and P = (1/ζ-ζ)^{3/2}D_ζf. So (3.4) with ρ = 1 gives

  ζD_ζf|_S = ∫_Vk g dρ-(1/ζ-ζ)^{-3/2}∫_VV_νf̂dρ+ζ(1/ζ-ζ)^{-3/2}P(ζ,ρ_1),  k = ¼((ρ-ζ²)/(1-ζ²))^{3/2}.       (4.5)

Put χ_c(ζ) = χ(ζ,ρ_c(ζ)) and

  ϰ_1(ζ) = k(ζ,ρ_c)Γ(ζ)^{-1/2} = ¼ρ_*^{3/2}k_0^{-1/2}+O(γ_1),  ϰ_2 = 12χ_cϰ_1 = 12χ_0(ρ_*)ϰ_1+O(γ_1).          (4.6)

Both are even holomorphic functions on A_K close to positive constants. Note that k, ∂_ρk, χ and ∂_ρ|_ζχ are bounded by C_a, since ∂_ρ|_ζχ = χ_0'+O(γ_1).

**Lemma 4.4 (welding).** Let ϰ be an even holomorphic function on A_K, close to a positive constant. x(A_K) is an annular domain; its outer boundary curve is δ = 0, its inner one is the image of |ζ| = c_3. Let Π be the projection of holomorphic functions on x(A_K) onto those holomorphic in 𝒳_K, along the functions that are holomorphic outside the inner curve and vanish at infinity. Then P_ϰg := Π[ϰ·(g∘σ)] is an isomorphism H_q → Bdry_q for every q > 0.

*Proof.* Let 𝔻 = {|s| < K} and let 𝒪 be the complement in the Riemann sphere of {x(ζ) : c_3 ≤ |ζ| ≤ 1}. Both are discs. By Lemma 2.2(c), σ as a function of x maps x(A_K) ⊂ 𝒪 biholomorphically onto an annular domain in 𝔻. The curve δ = 0, which lies inside 𝒪, goes to the boundary of 𝔻. The boundary of 𝒪 goes to a curve inside 𝔻. Glue 𝔻 and 𝒪 along σ. The result is a compact Hausdorff surface, and it is simply connected as the union of two discs that meet in an annulus. So it is the Riemann sphere. So every holomorphic function v on x(A_K) has the form v = g_1∘σ-G_1, g_1 holomorphic on 𝔻, G_1 on 𝒪, and the pair is unique up to a common constant. We fix the constant by G_1(∞) = 0.
In particular log ϰ = k_𝒪-k_𝔻∘σ. Let Φ be holomorphic on 𝒳_K. P_ϰg = Φ means ϰ·g∘σ = Φ+G' with G' holomorphic on 𝒪, G'(∞) = 0; that is, (e^{-k_𝔻}g)∘σ-e^{-k_𝒪}G' = e^{-k_𝒪}Φ. By the splitting of e^{-k_𝒪}Φ there is exactly one solution g = e^{k_𝔻}g_1.
G' and k_𝒪 are holomorphic across δ = 0, so they are bounded there, and so is k_𝔻 near |s| = K. By |σ| = Ke^{-δ}, 1-|s|/K and δ are comparable at s = σ(ζ). So g ∈ H_q if and only if Φ ∈ Bdry_q. P_ϰ is bounded, because Πv-v can be bounded by v on a fixed curve inside. The inverse is bounded by the open mapping theorem. QED

### 4.3 A priori estimate and index
For θ ∈ [0,1] let Mom^θ be defined like Mom_s, with 12(θλχ̇+χℓ(s)) on the right of the second equation in (4.2). So Mom^1 = Mom_s, and Mom^θ is affine in θ.

The coupling term λχ̇ has the same order as the main term χℓ(s), so it cannot be treated as an error. The point of the next lemma is that its leading part is bounded by the data.

**Lemma 4.5.** Let a ∈ [7/4,5/2]. If γ_1^* is small, there are C and c' > 0, independent of θ and of the admissible pair, with

  ‖(β,ℓ)‖ ≤ C‖Mom^θ(β,ℓ)‖+C sup_{|s|≤K(1-c')}(|β|+|ℓ|).                                           (4.7)

*Proof.* Let N = ‖Mom^θ(β,ℓ)‖ and T = ‖(β,ℓ)‖.
*χ̇ on V-paths.* f̂ = (η-ζ)^{3/2}χ̇, P = D_ζf̂. By (4.3), ∫_V|V_νf̂||dη'| ≤ CTδ^{-a+1/2}. For Re ξ ≥ 0 integrate (1.8) from ρ' = 1. There |P| ≤ CNδ^{-a-1/2}, since P is a multiple of m_1 on S. Lemma 2.3(a) gives |P| ≤ CNδ^{-a-1/2}+CT[(δ+|ξ|²)^{-a-1/2}+δ^{-a+1/2}]. For Re ξ ≤ 0 integrate from ρ_1. This gives the same bound without N. So at every point of N_K

  |P| ≤ CNδ^{-a-1/2}+CT[(δ+|ξ|²)^{-a-1/2}+δ^{-a+1/2}].

Integrate P along H-paths. At their end f̂ = 0 or |f̂| ≤ CT. By (2.7) and ∫_0^∞(δ+|ξ|²+u)^{-a-1/2}du:

  |f̂| ≤ CNδ^{-a+1/2}+CT[(δ+|ξ|²)^{-a+1/2}+δ^{-a+3/2}],  so  ∫_V|χ̇||dρ| ≤ CNδ^{-a+1/2}+CTδ^{-a+1}.      (4.8)

*Second component.* Use (4.5) for α̇, with Lemma 4.3 for g = ℓ, q = a and 12χk in place of k. The coupling is bounded by (4.8), the term with V_ν by CTδ^{-a+3/2} from (4.3), the base term by CT. So

  ϰ_2(𝒥ℓ)(σ(ζ)) = O(Nδ^{-a+1/2}+Tδ^{-a+1})+C_ϵγ_1Tδ^{-a+1/2}.

σ(A_K) contains all s with K(1-t_1) ≤ |s| < K for small t_1 > 0. There, with 1-|s|/K comparable to δ, |𝒥ℓ| ≤ (1-|s|/K)^{-a+1/2}(CN+(C_ϵγ_1+Ct_1^{1/2})T). For |s| ≤ K(1-t_1), |𝒥ℓ| ≤ 2sup_{|s|≤K(1-t_1)}|ℓ|. So by Lemma 4.2

  ‖ℓ‖_a ≤ CN+(C_ϵγ_1+Ct_1^{1/2})T+C(t_1)sup_{|s|≤K(1-t_1)}|ℓ|.

*First component.* Use (4.5) for χ̇ with Lemma 4.3 for g = β and g = 2ℓ+sℓ', q = a+1. The term with V_ν is ≤ CTδ^{-a+1/2}. So ϰ_1(𝒥β-λχ_c𝒥[2ℓ+sℓ'])(σ) = m_1+O(Tδ^{-a})+C_ϵγ_1Tδ^{-a-1/2}. As ‖2ℓ+sℓ'‖_{a+1} ≤ C_a‖ℓ‖_a, and ‖ℓ‖_a was just bounded, ‖β‖_{a+1} is bounded in the same way.
Add the two bounds. The constants in front of γ_1T come from ϰ_i⁻¹, 𝒥⁻¹, Lemma 4.3 and Cauchy's estimate for ℓ'. They do not depend on K_0. So these terms are absorbed on the left if γ_1^* is small, which is a condition on ϵ, ι only. The constants in front of t_1^{1/2}T depend on K_0; t_1 is chosen after K_0 and absorbs them. Take c' = t_1. QED

**Lemma 4.6.** For every admissible pair, a ∈ [7/4,5/2] and θ ∈ [0,1], Mom^θ is a Fredholm operator of index 0.

*Proof.* By Montel's theorem bounded sequences in H_{a+1} x H_a have subsequences that converge uniformly on |s| ≤ K(1-c'). So the last term of (4.7) is the norm of a compact map. Peetre's lemma applies: if X, Y are Banach spaces, T: X → Y is bounded, K_c is a compact map from X to a Banach space and ‖x‖ ≤ C(‖Tx‖+‖K_cx‖) for all x, then ker T is finite-dimensional and T(X) is closed. So Mom^θ has a finite-dimensional kernel and closed range.
*θ = 0.* By (4.5), Lemma 4.3 for a fixed pair, and m_i = Πm_i,

  Mom^0(β,ℓ) = ( P_{ϰ_1}𝒥β-λΠ[(ϰ_1χ_c)·(𝒥[2ℓ+sℓ']∘σ)], P_{ϰ_2}𝒥ℓ )+(remainder).

The remainder maps the unit ball to functions bounded by C''δ^{-a} and C''δ^{-a+1}. This is better by δ^{1/2} than the weights of Bdry_{a+1/2} and Bdry_{a-1/2}, so by Montel's theorem the remainder is compact. The main part is triangular, with isomorphisms on the diagonal by Lemmas 4.2 and 4.4. So the index is 0.
*All θ.* Let Θ be the set of θ for which Mom^θ is Fredholm of index 0. It is open, since the index is locally constant. Let θ_i → θ, θ_i ∈ Θ, T_i = Mom^{θ_i}, T = Mom^θ. Write the domain as ker T ⊕ X_1, k = dim ker T. T is bounded below on X_1, so T_i is, for large i. As T_i has index 0, T_i(X_1) has codimension k. Suppose T(X_1) had codimension > k. Then there is a subspace F_1 of dimension k+1 with F_1 ∩ T(X_1) = 0, and (x,f) ↦ Tx+f is bounded below on X_1 x F_1. For large i the same is true for T_i. So F_1 ∩ T_i(X_1) = 0, a contradiction. So T is Fredholm, and its index is that of T_i, which is 0. So Θ is closed, and Θ = [0,1]. QED

### 4.4 Proof of Theorem 4.1
*(i) Injectivity for s = s_0.* (χ_0,K) is admissible with γ = 0. Let H_q^o, Bdry_q^o be the closures of the polynomials. For q' < q, H_{q'} ⊂ H_q^o, by g(ts) → g(s), t → 1; and Bdry_{q'} ⊂ Bdry_q^o, by d(tx) → d(x), because δ grows when x is replaced by tx (proof of Lemma 2.5). For exponents a' slightly smaller than a, all operators of Lemmas 4.2 to 4.6 act between the spaces with a' in the same way. So by density they map the small spaces H^o, Bdry^o to each other, and the isomorphisms and the compact remainder keep their properties. So Mom_{s_0} is Fredholm of index 0 from H_{a+1}^o x H_a^o to Bdry_{a+1/2}^o x Bdry_{a-1/2}^o, for a ∈ [2,5/2].
Its range is closed. By (T4) with β = B_*', sℓ = L_* and m_1 = ½d_1, m_2 = ½d_3 it contains all pairs of polynomials. So it is everything, and the kernel is 0. For a ∈ [2,9/4] and a < a' ≤ 5/2, H_{a+1} x H_a ⊂ H_{a'+1}^o x H_{a'}^o. So Mom_{s_0} is injective on H_{a+1} x H_a, for every K ∈ [K_0,2K_0].
*(ii) Uniform estimate.* Claim: for small γ_0, ‖(β,ℓ)‖ ≤ C‖Mom_s(β,ℓ)‖ for all γ_0-admissible pairs. Otherwise there are γ^{(i)}-admissible pairs (χ_i,K_i), γ^{(i)} → 0, K_i → K_∞, and (β_i,ℓ_i) of norm 1 with Mom(β_i,ℓ_i) → 0. A subsequence converges locally uniformly on |s| < K_∞ to some (β,ℓ) ∈ H_{a+1} x H_a. On the real ball |s_i| ≤ C_a, which is much smaller than K_0. So the right sides of (4.2) converge uniformly there. The solutions converge in C¹ up to S, by the following argument. By (3.2) χ̇_i is bounded in C¹ of the core, which contains the closed real ball. So a subsequence converges uniformly. Move λ²χ̇_i to the right side. Then Lap_5χ̇_i converges uniformly. For the Dirichlet problem in the ball of Rⁿ the Green function satisfies |∇_xG(x,x')| ≤ C|x-x'|^{1-n}, so ‖f‖_{C¹} ≤ C sup|Lap_nf| for f = 0 on S. Hence χ̇_i converges in C¹ of the closed ball. The limit solves the limit equation and is even in z, so it is the solution that belongs to (β,ℓ); as it is unique, the whole sequence converges. The same estimate gives the convergence of α̇_i. So Mom_{s_0}(β,ℓ) = 0 on the real part of S. By analyticity it vanishes, and (β,ℓ) = 0 by (i). So the last term of (4.7) tends to 0, and ‖(β_i,ℓ_i)‖ → 0. This is a contradiction.
*(iii)* By (ii) the kernel is 0, and by Lemma 4.6 the index is 0. So Mom_s is an isomorphism, with the bound of (ii). QED

## 5. The linearised problem

### 5.1 States, data, solutions
Let Ω_K = {η : 1/η ∈ A_K or |η| ≤ 1/c_3(K)}. By Lemma 2.3(c), ζ and η lie in Ω_K for all points of Dom(s,K). So h(ζ), h(η) make sense for h holomorphic in Ω_K.

A *state* on (s,K) is Ξ = (χ,α,b_*,κ,u; L,B; h; X; τ), s = yχ, with:
- the five functions are C¹-regular on Dom(s,K), Lap_n of each (n = 5,5,4,2,3) exists and is regular, and χ = b_* = 0 on S;
- L, B are holomorphic in |s| < K, L(0) = B(0) = 0; h is odd and holomorphic in Ω_K; X is holomorphic in 𝒳_K; τ is a number.

‖Ξ-Ξ_0‖_{St(K)} is the maximum of the sup norms of the differences of: the five functions, D_ζ and D_η of them on Dom(s,K); their second derivatives by D_ζ, D_η on Z(K); L, B and their derivatives up to order 3 on |s| < K; h, h', h'' on Ω_K; X; τ. 𝒮_γ(K) is the set of states with this norm ≤ γ and (χ,K) γ-admissible. By Lemma 2.2(b), Lemma 2.4 and Lemma 1.1, for a state in 𝒮_{γ_0}(K) and μ < μ_1(K_0) all components of 𝐅(Ξ;μ) are defined and bounded, those of (S1) to (S5) for ζ ∈ A_K or c_3 ≤ |ζ| ≤ 1. The interior components are regular functions.

*Pairs.* Pair_q is the space of (d,D), where d ∈ Bdry_q and D is even and holomorphic on {ζ : ζ or 1/ζ in A_K, or c_3 ≤ |ζ| ≤ 1/c_3} with

  D(ζ)-D(1/ζ) = ζ(d/dζ)d(x(ζ)),  |D| ≤ Qδ^{-q} on A_K, |D| ≤ Q for c_1 ≤ |ζ| ≤ 1.                  (5.1)

If g(ζ,η) is symmetric, then (g, ζD_ζg) on S satisfies the identity, by (1.5). So the two components of (S2) form a pair, and those of (S3) too. If (d,D) and (d,D') are pairs, then D-D' is a function of x.

*Data space* 𝕐(s,K): lists (g_1,...,g_5; e_1; (d_2,D_2); d_4; (d_5,D_5); d_6) with

| | exponent 5/2 | exponent 3/2 |
|---|---|---|
| interior | g_1, g_4 ∈ Src | g_2, g_3, g_5 ∈ Src |
| on S | e_1, d_4, d_6 ∈ Bdry | (d_2,D_2), (d_5,D_5) ∈ Pair |

*Solution space* 𝕏(s,K): lists v = (χ̇,α̇,ḃ_*,κ̇,u̇; L̇,Ḃ; ḣ; Ẋ; τ̇), L̇ = sℓ(s), Ḃ = ∫_0^sβ. The norm is the smallest Q with
- ‖f‖_{C¹(Core_1)} ≤ Q for f = χ̇,α̇,ḃ_*,u̇; |κ̇| ≤ Q on Core_1; ‖β‖_3+‖ℓ‖_2 ≤ Q; |τ̇| ≤ Q; ‖Ẋ‖_{Bdry_{5/2}} ≤ Q;
- on N_K: |D_ζχ̇| ≤ Qδ^{-5/2}, |χ̇| ≤ Qδ^{-3/2}; |f|, |D_ζf| ≤ Qδ^{-3/2} for f = α̇,ḃ_*,u̇; κ̇ = k_1+D_ηk_2 with |k_1|, |k_2| ≤ Qδ^{-3/2} (pieces as in (3.1)); ‖κ̇|_S‖_{Bdry_{5/2}} ≤ Q;
- |ḣ| ≤ Q for |η| ≤ 1/c_1, and |ḣ(1/ζ)| ≤ Qδ(ζ)^{-3/2} on A_K.

By Cauchy's estimate also |ḣ'| ≤ CQ for |η| ≤ 1/c_1 (in a neighbourhood of |ζ| = c_1 one has δ ≥ ϵ), and |ḣ'(1/ζ)| ≤ CQδ^{-5/2} on A_K.
For v let ḃ_S = ζD_ζḃ_*|_S, let ḣ_* be the odd function with ḣ_*' = (1-ζ⁻²)ḃ_S, and Ḣ = ḣ+ḣ_*, ḃ = (ḣ(ζ)-ḣ(η))/(ζ-η)+ḃ_*. As in Section 1.3, ḣ_*(1/ζ) = ḣ_*(ζ). From |ḃ_S| ≤ Qδ^{-3/2}, |ḣ_*'| ≤ CQδ^{-3/2} and |ḣ_*| ≤ CQδ^{-1/2} on A_K.

### 5.2 The limit operator
For an admissible (χ,K) let 𝐋_sv = data be the problem

- (a) Lap_5χ̇+λ²χ̇+λy⁻¹(sL̇)'(s)-β(s) = g_1;  ζD_ζχ̇ = e_1 on S (and χ̇ = 0 on S);
- (b) Lap_5α̇-12(λχ̇+y⁻¹L̇(s)) = g_2;  (α̇,ζD_ζα̇) = (d_2,D_2) on S;
- (c) Lap_4ḃ_* = g_3 (and ḃ_* = 0 on S);
- (d) 2Lap_2κ̇ = g_4;  κ̇-½(Ḣ'(ζ)+Ḣ'(1/ζ)) = d_4 on S;
- (e) Lap_3u̇-6κ̇-12Ḃ(s)-12λ²Ayχ̇+r∂_rḃ = g_5;  on S, u̇-½(ζ⁻¹Ḣ(ζ)+ζḢ(1/ζ)) = d_5 and ζD_ζu̇-[½Ḣ'(ζ)-¾ζ⁻¹Ḣ(ζ)-¼ζḢ(1/ζ)] = D_5;
- (f) τ̇-2u̇-2X_0xẊ = d_6 on S.                                                                   (5.2)

**Proposition 5.1.** For K_0 large, γ_0 small and every γ_0-admissible (χ,K), K ∈ [K_0,2K_0], (5.2) has for every element of 𝕐(s,K) exactly one solution v = 𝐑_s(data) in 𝕏(s,K), and ‖v‖ ≤ C‖data‖.

*Proof. (a), (b).* Let χ^g, α^g solve Lap_5χ^g+λ²χ^g = g_1, χ^g = 0 on S, and Lap_5α^g = 12λχ^g+g_2, α^g = d_2 on S. Theorem 3.1 with q = 5/2 gives |χ^g| ≤ Cδ^{-3/2}‖g_1‖, |D_ζχ^g| ≤ Cδ^{-5/2}‖g_1‖. So χ^g ∈ Src_{3/2}, and Theorem 3.1 with q = 3/2 applies to α^g. What remains is

  Mom_s(β,ℓ) = (e_1-ζD_ζχ^g|_S, D_2-ζD_ζα^g|_S).

The second entry is a function of x, because D_2 and ζD_ζα^g belong to pairs with the same d_2. So the right side is in Bdry_{5/2} x Bdry_{3/2}. Theorem 4.1 with a = 2 gives (β,ℓ) ∈ H_3 x H_2, uniquely and with the bound. Then (4.3) bounds χ̇, α̇.
*(c)* Theorem 3.1 with q = 3/2.
*(d)* Lap_2 of ḣ'(ζ)+ḣ'(η) is 0. Write κ̇ = ½(ḣ'(ζ)+ḣ'(η))+κ°. Then 2Lap_2κ° = g_4, and on S κ° = d_4+½(ḣ_*'(ζ)+ḣ_*'(1/ζ)) = d_4+½(2-ζ²-ζ⁻²)ḃ_S = d_4+2xḃ_S, which is in Bdry_{5/2}. So κ° is determined without ḣ. It is the sum of the solution with zero data (Theorem 3.1, n = 2, q = 5/2) and of the harmonic function of Lemma 3.4 (q = 3/2). So κ° = k_1+D_ηk_2 with |k_i| ≤ Cδ^{-3/2}, and κ° ∈ Src_{3/2}.
*(e)* Write u̇ = ½(ηḣ(ζ)+ζḣ(η))+u°. By (1.3) all terms with ḣ cancel in the interior equation:

  Lap_3u° = 6κ°+12Ḃ(s)+12λ²Ayχ̇-r∂_rḃ_*+g_5,  u° = d_5' := d_5+½(ζ⁻¹+ζ)ḣ_*(ζ) on S.                 (5.3)

The right side is in Src_{3/2}: |Ḃ(s)| ≤ C(1-|s|/K)⁻² ≤ C(δ+|ξ|²)⁻², |yχ̇| ≤ Cδ^{-3/2}, and r∂_rḃ_* = ζD_ζḃ_*+D_η(ηḃ_*)-ḃ_*. And d_5' ∈ Bdry_{3/2}. So u° is determined, with |u°|, |D_ζu°| ≤ Cδ^{-3/2}.
The second condition on S determines ḣ. On S, ζD_ζ[½(ηḣ(ζ)+ζḣ(η))] = ½ḣ'(ζ)+½ζḣ(1/ζ). So ḣ' cancels, and there remains

  ζ⁻¹ḣ(ζ)+ζḣ(1/ζ) = g_h := (4/3)(D_5'-ζD_ζu°|_S),  D_5' = D_5+½ḣ_*'(ζ)-¾ζ⁻¹ḣ_*(ζ)-¼ζḣ_*(1/ζ).          (5.4)

(d_5',D_5') is a pair, because the terms with ḣ_* are the value and ζD_ζ of ½ρ^{-1/2}(ζ⁻¹ḣ_*(ζ)+η⁻¹ḣ_*(η)) on S. (d_5',ζD_ζu°) is a pair too. So g_h is a function of x: g_h = Σ_kg_kζ^{2k}, g_{-k} = g_k, |g_h| ≤ Cδ^{-3/2}. The only odd solution of (5.4) that is holomorphic in Ω_K is ḣ(ζ) = ζ(½g_0+Σ_{k≥1}g_kζ^{2k}). It is bounded for |ζ| ≤ 1/c_1, and |ζḣ(1/ζ)| = |g_h-ζ⁻¹ḣ(ζ)| ≤ Cδ^{-3/2} on A_K. The bounds for u̇ and D_ζu̇ = ½(ηḣ'(ζ)+ḣ(η))+D_ζu° follow with |ḣ(η)| ≤ Cδ(ζ/ρ)^{-3/2} ≤ Cδ(ζ)^{-3/2}. For κ̇ use ½ḣ'(η) = D_η(½ḣ(η)).
*(f)* At x = 0: τ̇ = 2u̇+d_6 there. Then Ẋ = (τ̇-2u̇-d_6)/(2X_0x) is holomorphic in 𝒳_K. The maximum principle in a small disc around x = 0 bounds it there.
Every step was forced, so the solution is unique. QED

### 5.3 The exact linearisation
**Proposition 5.2.** Let μ ≤ μ_1, γ ≤ γ_0, Ξ ∈ 𝒮_γ(K), K ∈ [K_0,2K_0]. Then

  ‖D𝐅(Ξ;μ)v-𝐋_sv‖_{𝕐(s,K)} ≤ C(μ+γ)‖v‖_{𝕏(s,K)}.                                                 (5.5)

If C(μ+γ) is small enough, then D𝐅(Ξ;μ)v = data has for all data ∈ 𝕐(s,K) exactly one solution v ∈ 𝕏(s,K), and ‖v‖ ≤ C‖data‖.

*Proof of (5.5).* D𝐅 and 𝐋_s contain the same second-order operators, and L̇, Ḃ, β are composed with the same s. Let Q = ‖v‖. The difference consists of three groups of terms.

*(1) From L-λs and B-λ²As.* In (a): [(LL')'(s)-λ²]χ̇-yB''(s)χ̇, and y⁻¹((L-λs)L̇)'(s) = χ[2lℓ+s(lℓ)'](s) with l = L/s-λ = ∫_0^1(L'(ts)-λ)dt. The first is ≤ CγQδ^{-3/2}. The second is ≤ CγQ(1-|s|/K)⁻³ ≤ CγQ(δ+|ξ|²)⁻³, a piece g_1 for q = 5/2. In (b): 12(L'(s)-λ)χ̇. In (e): 12(B'(s)-λ²A)yχ̇. Both are ≤ CγQδ^{-3/2}.

*(2) From μN_i.* μDN_iv is μ times a sum of products c'g. Here c' is a holomorphic function of μ, ρ, y, τ, the fields of Ξ, their first derivatives and L, B, L', B' at s. On N_K ⊂ Z(K), c' and D_ηc' are bounded, because the second derivatives of the state are bounded on Z(K) and L, B in C³. The factors g and their bounds on N_K:

| g | how it is estimated | space | occurs in |
|---|---|---|---|
| χ̇, α̇, ḃ, u̇, τ̇ | ≤ CQδ^{-3/2} | Src_{3/2} | all |
| D_ζα̇, D_ζḃ, D_ζu̇ | ≤ CQδ^{-3/2}; for ḃ: \|ζ\| < c_3, so ḣ'(ζ) is bounded, and \|ḣ(η)\| ≤ CQδ^{-3/2} | Src_{3/2} | 𝓕_1, 𝓕_2, 𝓕_4, 𝓕_5 |
| D_ηf, f = χ̇,α̇,ḃ,u̇ | c'D_ηf = D_η(c'f)-(D_ηc')f, \|f\| ≤ CQδ^{-3/2} | Src_{3/2} | with χ̇ only 𝓕_1, 𝓕_4 |
| κ̇ = k_1+D_ηk_2 | c'k_1+D_η(c'k_2)-(D_ηc')k_2 | Src_{3/2} | all |
| D_ζχ̇ | ≤ CQδ^{-5/2} | Src_{5/2} | only 𝓕_1, 𝓕_4 |
| ℓ(s), Ḃ(s), variations of I_1, I_2 | ≤ CQ(δ+\|ξ\|²)⁻² | Src_{3/2} | all |
| β(s), L̇'(s) | ≤ CQ(δ+\|ξ\|²)⁻³ | Src_{5/2} | only 𝓕_1, 𝓕_4 |

By (3.1), Src_{3/2} ⊂ Src_{5/2} with C. So every product lies in the space of its equation. On Core_1 all factors are ≤ CQ by Lemma 2.4 and Lemma 2.2(b). *Here the table of Section 1.1 is indispensable: D_ζχ̇ in 𝓕_2, 𝓕_3 or 𝓕_5 would only be in Src_{5/2}, and the scheme would fail.*

*(3) On S.* By Lemma 1.1 the variations in (S2), (S3) are ≤ CμQδ^{-3/2} on A_K, because ḣ(ζ), ḣ'(ζ) are bounded there, |ḣ(1/ζ)| ≤ Qδ^{-3/2} and |ḣ_*'(ζ)| ≤ CQδ^{-3/2}. They are the value and ζD_ζ of one symmetric function, so they are pairs. In (S4) also Ḣ'(1/ζ) occurs: |ḣ'(1/ζ)| ≤ CQδ^{-5/2} and ḣ_*'(1/ζ) = (1-ζ²)ḃ_S. This is in Bdry_{5/2}. (S1) gives -½μẊ. (S5) gives -2(X-X_0)xẊ and μ times terms in τ̇, u̇, α̇, ḃ, κ̇, Ẋ on S, all in Bdry_{5/2} with the factor C(γ+μ). This proves (5.5).

*Proof of the solvability.* Let 𝐓w = (D𝐅-𝐋_s)𝐑_sw. By (5.5) ‖𝐓‖ ≤ ½ on 𝕐 = 𝕐(s,K) for small μ+γ. The Neumann series needs care, because 𝕐 is not complete: the norm (3.1) does not control g_3 enough to make limits regular in ζ. The following claim replaces completeness.

*Claim.* For K' < K the components of 𝐓w are bounded by C(K')‖w‖ on Dom(s,K') and 𝒳_{K'}.
Let v = 𝐑_sw. On Dom(s,K'), δ_K ≥ log(K/K') in the collar, and |s| ≤ K'. So χ̇, α̇, ḃ_*, u̇ and their D_ζ, and ḣ(1/ζ), Ẋ are bounded by C(K')‖w‖. By ηD_ηf = ζD_ζf-ζ∂_ζ|_ρf and Cauchy's estimate in ζ at fixed ρ, their D_η are, too (use a K'' between K' and K). ℓ, β, Ḃ, ℓ' are bounded on |s| ≤ K'. κ̇ is the sum of ½(ḣ'(ζ)+ḣ'(η)), of Φ(ζ)+Φ(η) from Lemma 3.4, and of a solution with zero data from Theorem 3.1; all three are bounded pointwise. D𝐅-𝐋_s contains only these quantities. This proves the claim.

Let w_0 be the data and w_i = (-𝐓)^iw_0, so ‖w_i‖ ≤ 2^{-i}‖w_0‖. By the claim Σw_i converges uniformly on every Dom(s,K'), so w = Σw_i is regular. On N_K choose for each w_i pieces as in (3.1) with Q = 2·2^{-i}‖w_0‖. The sums g_1, g_2, g_3 of the pieces converge uniformly on compact parts of each slice. The sum of the D_ηg_{3,i} does so too, since it equals the sum of w_i-g_{1,i}-g_{2,i}. So D_ηg_3 = w-g_1-g_2, and w ∈ 𝕐 with ‖w‖ ≤ 4‖w_0‖. The boundary components converge in the Banach spaces Bdry and Pair. The same argument for the tails gives ‖w-Σ_{i≤m}w_i‖ ≤ 4·2^{-m}‖w_0‖. So the series converges to w in the norm of 𝕐, 𝐓w = Σ𝐓w_i = w_0-w, and v = 𝐑_sw satisfies D𝐅v = w+𝐓w = w_0, ‖v‖ ≤ C‖w_0‖.
*Uniqueness.* If D𝐅v = 0, v ∈ 𝕏, then 𝐋_sv = -(D𝐅-𝐋_s)v ∈ 𝕐, so v = -𝐑_s(D𝐅-𝐋_s)v and ‖v‖ ≤ ½‖v‖ for small μ+γ. QED

## 6. Newton's method

### 6.1 The domain moves
**Lemma 6.1.** There is c_4 > 0, depending on K_0, such that the following holds. Let K_0 ≤ K < K+w ≤ 2K_0, K_1 = K+w/2, and let (χ,K+w) be γ-admissible. Let χ⁺ be C¹-regular on Dom(s,K_1) and let χ⁺-χ, its first derivatives there, and its second derivatives on Z(K_1) (all by D_ζ, D_η) be bounded by t ≤ c_4w². Let γ+t ≤ γ_0. Then (χ⁺,K) is (γ+t)-admissible with K⁺ = K+w/4, and Dom(s⁺,K+w/4) ⊂ Dom(s,K_1), s⁺ = yχ⁺. Moreover, if (ζ,ρ) ∈ Dom(s⁺,K+w/4) and |ζ̃/ζ-1| ≤ c_4w², then (ζ̃,ρ) ∈ Dom(s,K_1).

*Proof.* Let K_2 = K+w/4. The index 1 refers to (χ,K_1), the sign ⁺ to (χ⁺,K_2). In this proof C, c depend on K_0. log(K_1/K_2) ≥ w/(16K_0).
*Core.* c(K_2)/c(K_1) ≥ 1+cw. So Core_1(K_2) ⊂ Core_1(K_1), with relative room cw in ζ and η.
*Critical points.* Let c_5 > 0 be small, and consider the ζ with δ_1(ζ) ≥ c_5w, |ζ| < 2c(K_0). Let 𝔻_ζ be the closed disc around ρ_c(ζ) with radius r_1 = (c_5w)^{1/2}/20. It lies in the slice of Dom(s,K_1): the sector condition holds because r_1 < δ_1^{1/2}/10, and 𝔻_ζ ⊂ 𝒩 if c_5 is small against ι²/K_0. (For |ζ| ≥ c_3(K_1) the slice contains all of 𝒩.) On 𝔻_ζ, |∂_ρ(Σ⁺-Σ)| ≤ Ct. On its boundary |∂_ρΣ| ≥ ½|E''(ρ_*)|r_1, by (2.5). If c_4 is small against c_5, Ct < ½|E''(ρ_*)|r_1, and Rouché's theorem gives exactly one zero ρ_c⁺ of ∂_ρΣ⁺ in 𝔻_ζ. It is holomorphic and even in ζ. And |ρ_c⁺-ρ_c| ≤ Ct, |Σ_c⁺-Σ_c| ≤ Ct. The point (ζ,ρ_c⁺) lies in Dom(s,K_1), where |χ⁺-χ_0| and the derivatives are ≤ γ+t ≤ γ_0. So at this point 0 = ∂_ρΣ⁺ = E'(ρ_c⁺)+O(γ_1) with the same constant as for the original pair. As E''(ρ_*) ≠ 0, |ρ_c⁺-ρ_*| ≤ C_aγ_1, which is less than ϵ/2, and |arg ρ_c⁺| < ι/2, if γ_1^* is small. So ρ_c⁺ stays in 𝒩 with a fixed distance from its boundary. This bound compares with ρ_* and not with the previous step, so nothing accumulates in the iteration of Section 6.3. So where δ_1 ≥ c_5w,

  δ_1-δ⁺ = log(K_1/K_2)+log|Σ_c⁺/Σ_c| ≥ w/(16K_0)-Ct ≥ 2c_5w                                        (6.1)

for small c_5 and c_4. Follow a ray inwards from |ζ| = 2c(K_0). By (6.1), δ⁺ reaches 0 at a point with δ_1 ≥ 2c_5w, before δ_1 = c_5w. Near this point ρ_c⁺ is still defined. This gives (A1) for (χ⁺,K) with K⁺ = K_2, and δ_1 ≥ 2c_5w wherever δ⁺ > 0.
*Sectors.* Let (ζ,ρ) be in the set N_{K_2} formed with χ⁺. If |ζ| ≥ c_3(K_1), the point lies in Core_1(K_1). Otherwise δ_1 < 1, so δ_1^{1/2}-(δ⁺)^{1/2} ≥ ½(δ_1-δ⁺) ≥ c_5w, and

  |Im(ρ-ρ_c)| ≤ (|Re(ρ-ρ_c⁺)|+(δ⁺)^{1/2})/10+Ct ≤ (|Re(ρ-ρ_c)|+δ_1^{1/2})/10-c_5w/10+2Ct.

So the sector condition for (χ,K_1) holds with room c_5w/20. This shows Dom(s⁺,K_2) ⊂ Dom(s,K_1), so also Z⁺(K_2) ⊂ Z(K_1), and (A2) follows.
*Displacement.* If ζ is changed by the factor ζ̃/ζ, ρ_c changes by ≤ Cc_4w², and δ_1^{1/2} by ≤ Cc_4w²/(c_5w)^{1/2}. Both are below c_5w/100 for small c_4. QED

### 6.2 One step
For Ξ ∈ 𝒮_{γ_0}(K) let 𝓔(Ξ,K) be the sum of the sup norms of all components of 𝐅(Ξ;μ), the interior ones on Dom(s,K), the others for ζ ∈ A_K or c_3 ≤ |ζ| ≤ 1. By (R1), ‖𝐅(Ξ;μ)‖_{𝕐(s,K)} ≤ C𝓔(Ξ,K).

**Proposition 6.2.** There are m and C, depending on K_0, such that the following holds for K_0 ≤ K < K+w ≤ 2K_0 and μ, γ_0 so small that Proposition 5.2 applies. Let Ξ ∈ 𝒮_γ(K+w), γ ≤ γ_0/2, 𝓔 = 𝓔(Ξ,K+w), and Cw^{-m}𝓔 ≤ min(1,γ_0/2). Let v be the solution of D𝐅(Ξ;μ)v = -𝐅(Ξ;μ) on (s,K+3w/4). Then Ξ⁺ = Ξ+v belongs to 𝒮_{γ⁺}(K) with γ⁺ = γ+Cw^{-m}𝓔, and 𝓔(Ξ⁺,K) ≤ Cw^{-m}𝓔².

*Proof.* (χ,K+3w/4) is γ-admissible by Lemma 2.2(d). v exists by Proposition 5.2 and ‖v‖ ≤ C𝓔 in 𝕏(s,K+3w/4).
*Pointwise bounds on Dom(s,K_1), K_1 = K+w/2.* There δ, formed with K+3w/4, is ≥ cw in the collar. So all weighted bounds become ≤ Cw⁻³𝓔: for χ̇, α̇, ḃ_*, u̇, their D_ζ, κ̇ (by its three parts, as in the claim above), ḣ(1/ζ), Ẋ. By Cauchy's estimate in s, L̇, Ḃ and their derivatives up to order 3 are ≤ Cw^{-m}𝓔 on |s| ≤ K_1. The other derivatives follow in this order: D_ηf from ηD_ηf = ζD_ζf-ζ∂_ζ|_ρf; ḣ', ḣ'' and the derivatives of Φ from Cauchy's estimate for functions of one variable; Lap_n of each function from the equation D𝐅v = -𝐅; second derivatives on Z(K_1) from Remark 3.3. Each use of Cauchy's estimate shrinks the domain a little. The room is c_4w² by Lemma 6.1 with χ⁺ = χ, applied between finitely many values between K_1 and K+3w/4. The estimate in ζ at fixed ρ covers all of Z, also its part in the core. So ‖v‖_{St(K_1)} ≤ t := Cw^{-m}𝓔.
*New domain.* If m is large and Cw^{-m}𝓔 ≤ 1, then after increasing m and C we have t ≤ c_4w². Lemma 6.1 gives that (χ⁺,K) is admissible and Dom(s⁺,K) ⊂ Dom(s,K_1). For 0 ≤ θ ≤ 1 put s_θ = y(χ+θχ̇). On Dom(s⁺,K), |s⁺| < K by Lemma 2.2(b), so |s_θ| ≤ K+Ct < K_1, and L+θL̇, B+θḂ are defined at s_θ. So Ξ⁺ ∈ 𝒮_{γ+t}(K).
*Quadratic error.* On Dom(s⁺,K) and on S, 𝐅(Ξ⁺;μ) = ∫_0^1(1-θ)(d/dθ)²𝐅(Ξ+θv;μ)dθ. The operators Lap_n are linear and drop out. For L_θ = L+θL̇, B_θ = B+θḂ

  (d/dθ)²[y⁻¹L_θL_θ'(s_θ)] = 2y⁻¹L̇L̇'(s_θ)+2(L_θL̇)''(s_θ)χ̇+(L_θL_θ')''(s_θ)yχ̇²,
  (d/dθ)²[B_θ'(s_θ)] = 2β'(s_θ)yχ̇+B_θ'''(s_θ)y²χ̇²,

and y⁻¹L̇(s_θ) = (χ+θχ̇)ℓ(s_θ), so no division by y remains, and at most three derivatives of L, B occur. The terms y⁻¹L, B and N_i are treated in the same way: N_i is holomorphic in bounded arguments, and the first-order expressions are bounded by Lemma 2.4. The boundary terms are holomorphic in bounded arguments too, by Lemma 1.1. So 𝓔(Ξ⁺,K) ≤ Ct². Rename m and C. QED

### 6.3 Existence
**Theorem 6.3.** For small μ > 0 there is Ξ = (χ,α,b_*,κ,u;L,B;h;X;τ), real at real points, with the following properties. The five functions are C¹-regular on Core_1(K_0); L, B are holomorphic in |s| < K_0; h is holomorphic for |η| < 1/c_1(K_0) and X for x(ζ), c_1(K_0) < |ζ| ≤ 1; |s| ≤ K_0(1-ϵ) on Core_1(K_0). All differences to Ξ_0 (values and first derivatives of the fields, L, B in C³, h in C², X, τ) are ≤ Cμ. All components of 𝐅(Ξ;μ) vanish on Core_1(K_0), and those on S for c_1(K_0) < |ζ| ≤ 1.

*Proof.* Let R_i = K_0(1+2^{-i}), w_i = R_i-R_{i+1} = K_02^{-i-1}, i ≥ 0. Start with Ξ_0 on Dom(s_0,2K_0). It is a state, and (χ_0,2K_0) is admissible: ∂_ρΣ_0 is entire in (ζ²,ρ), and at ζ = 0 it has the simple zero ρ_*. As 𝐅(Ξ_0;0) = 0 at complex points and 𝐅 is holomorphic in μ, 𝓔_0 := 𝓔(Ξ_0,2K_0) ≤ Cμ. Apply Proposition 6.2 with K+w = R_i, K = R_{i+1}. For 𝓔_i = 𝓔(Ξ_i,R_i) this gives 𝓔_{i+1} ≤ C_12^{mi}𝓔_i² with fixed C_1, m ≥ 1. The numbers t_i = C_12^{m(i+1)}𝓔_i satisfy t_{i+1} ≤ t_i², so t_i ≤ (Cμ)^{2^i}. So for small μ the smallness conditions hold in every step, and the sum of all changes is ≤ ΣC2^{mi}𝓔_i ≤ Cμ ≤ γ_0/2.
*Limit.* Core_1(K_0) does not depend on s and lies in Dom(s_i,R_i) for every i. So there the five functions converge uniformly with D_ζ, D_η, and by Lemma 2.4 with f_ρ, f_y. L_i, B_i converge in C³ on |s| < K_0, h_i with two derivatives on |η| < 1/c_1(K_0), X_i for c_1(K_0) < |ζ| ≤ 1, and τ_i converges. |s| ≤ K_0(1-ϵ) on Core_1(K_0), by the proof of Lemma 2.2(b), which uses only |χ-χ_0| ≤ γ_0 there. The y-derivatives converge locally uniformly by Cauchy's estimate, so by (1.7) and the equations the second ρ-derivatives converge for ρ ≠ 0. So 𝐅(Ξ;μ) = lim𝐅(Ξ_i;μ) = 0. (No statement is made about the limit on the moving part of the domains, and none is needed.)
*Reality.* The map f(ζ,η) → conj f(conj ζ,conj η), with the corresponding maps for L, B, h, X, τ, leaves 𝐅 and Ξ_0 invariant, and 𝒲 is invariant under conjugation. By uniqueness in Proposition 5.2 all corrections v are invariant. So the fields are real at real points, and L, B, h, X, τ have real coefficients. QED

## 7. Regularity. End of the proof of Theorem E

Let Ξ be as in Theorem 6.3 and b = (h(ζ)-h(η))/(ζ-η)+b_*. Consider the closed real region 0 ≤ y ≤ ρ ≤ 1.

*Away from the centre, up to S.* At each ρ ∈ [0,1] the slice of Core_1(K_0) contains the disc |y| ≤ 2. So the fields f and f_ρ are holomorphic in y for |y| < 2 and continuous in (ρ,y), and all their y-derivatives are continuous. For ρ > 0 the equations in the form (1.7) express f_ρρ by ρ, y, the fields, f_ρ, f_y, f_ρy, f_yy and holomorphic functions of s. So f_ρρ and all its y-derivatives are continuous for 0 < ρ ≤ 1. Differentiate in ρ and use induction. All derivatives of all five fields in (ρ,y) are continuous for 0 < ρ ≤ 1. This includes the axis y = 0, the equator y = ρ and the surface ρ = 1.

*At the centre.* Here f^♭ is a second derivative in the sense of the variables (ϖ,z), so an induction must use the equations in the right order. For 0 < t < 1 let C^{k,t} be the set of functions f(ϖ,z) on r < ½, ϖ ≥ 0, whose even extension in ϖ is locally of class C^{k,t} in the disc.
(i) If f ∈ C^{k,t} and k ≥ 2, then f^♭ = ∫_0^1(∂_ϖ²f)(uϖ,z)du ∈ C^{k-2,t}.
(ii) f ∈ C^{k,t} if and only if F(X',z) = f(|X'|,z) is locally of class C^{k,t} in the ball of Rⁿ, X' ∈ R^{n-1}, n ≥ 2. "If" follows by restriction to a plane. "Only if": k = 0 is clear. For k = 1 the gradient of F is (f_ϖX'/|X'|, f_z), f_ϖ is odd, so |f_ϖ| ≤ Cϖ^t, and this compensates the Lipschitz constant 2/|X'| of X'/|X'|. For k ≥ 2 and n ≥ 3, F is a weak solution of ΔF = lift of f_zz+f_ϖϖ+(n-2)f^♭: off the axis the equation is classical, F is C¹ by the case k = 1, and the flux of ∇F through the tube |X'| = ε' about the axis is O(ε'^{n-2}) → 0. For n = 2 the lift is the even extension and nothing is to be shown. The right side is in C^{k-2,t} by (i) and induction; interior Schauder estimates give F ∈ C^{k,t}.
*Start.* The fields are C¹ in (ρ,y) up to ρ = 0. So as functions on the balls of R⁵, R⁵, R⁴, R², R³ they are C¹, and the equations hold weakly also across the single point r = 0, since the flux of a bounded gradient through small spheres tends to 0. All right sides are bounded, because f^♭ = 2f_ρ+2f_y. So the fields are in W^{2,q} for all q < ∞ and in C^{1,t}.
*Step.* Let all five fields be in C^{k,t}, k ≥ 1. The table in Section 1.1 gives:
1. 𝓕_3 = 0 contains values only, apart from Lap_4b. So b ∈ C^{k+2,t}, and b^♭ ∈ C^{k,t}.
2. 𝓕_5 = 0 contains first derivatives, and no f^♭ without a factor y (yf^♭ = ϖ∂_ϖf). So its right side is in C^{k-1,t}, u ∈ C^{k+1,t}, and u^♭ ∈ C^{k-1,t}.
3. 𝓕_2, 𝓕_1, 𝓕_4 contain in addition only b^♭ and u^♭. So α, χ, κ ∈ C^{k+1,t}.

So all fields are C^∞ near the centre, even in ϖ and in z. By Whitney's theorem on even functions they are smooth functions of (ϖ²,z²).

*Closeness.* The differences to Ξ_0 are O(μ) in C¹ of (ρ,y) and, for L, B, in C³. They satisfy linear equations with right sides O(μ). For ρ ≥ 1/16 the first argument bounds the second derivatives of the differences by Cμ. For r ≤ ½ the steps above with k = 1, applied to the differences in the same order, bound them by Cμ in C^{2,t} on r ≤ 0.4. So the five differences are O(μ) in C² of the closed ball. Finally |s| ≤ C on the ball, with C independent of K_0; take K_0 > 2C from the start. This proves Theorem E. QED

## 8. End of the proof of Theorem K

Let j > 0, let Ξ be the solution of Theorem E for μ = e^{1/2}, and let U, ω, Y, k, ψ, w_t, w_φ be given by Section 1.1.

### 8.1 Pressure
**Lemma 8.1.** For small e, p = 0 on S and 0 < p ≤ Ce² for r < 1.

*Proof.* On S, (S1) and (S5) give p = 0. Insert the scaling into (1.1), with G^tt = -1/F+Fω²/Y², G^tφ = Fω/Y², G^φφ = F/Y² and T² = τ̂+2e²B(s), T > 0:

  2p/ε_s = T²/F-1-e⁴Fyα²T²/R²+2e³σ_e^{-1/2}FαTyχL_1/R²-(e²/(σ_eR²))[ Fyχ²L_1²+(y|∇χ|²+4yχχ^♭+4χ²)/m ].       (8.1)

Of T²/F only the first order is needed: T² = 1-2e+O(e²), 1/F = 1-2eU_0+O(e²), so T²/F-1 = -2e(1+U_0)+O(e²) = e(1-ρ)+O(e²). All terms O(e²) are bounded in C¹, uniformly in e, by Theorem E (χ is bounded in C², and yχ^♭ = ϖ∂_ϖχ). So 2p/ε_s = e(1-ρ)+e²q_1 with |q_1|, |∇q_1| ≤ C. As p = 0 on S, q_1 = 0 on S, and |q_1| ≤ C(1-r). So 2p/ε_s ≥ e(1-r)(1+r-Ce) > 0 for r < 1, e < 1/C. And ε_s = O(e). QED

*Size of e.* At the centre ρ = y = 0, B(0) = 0, U_0 = -3/2, U_1 = -9/20. So T²/F = exp(-2e+3e+(9/10)e²+O(e³)), and (8.1) gives 2p/ε_s = e+e²(7/5-4χ_0(0)²)+O(e²μ). With χ_0(0) = AG(0) = 5.4676j this is the bound e(119.6j²-1.4) < 1 quoted in Section 0.

### 8.2 Matching
**(T1), Theorem 3.1 of `proof.md`.** Hypotheses: w_t, w_φ are smooth near the range of ψ and w_φ(0) = 0; U, ω = ϖ²α', Y = ϖ(1+β'), k, ψ = ϖ²χ' with U, α', β', k, χ' smooth on the ball and even in z; (U), (ω), (Y), (k), (ψ) hold; ∂_ϖY > 0; f is holomorphic for ½ < |ζ| < 2, commutes with conjugation, is odd, and |f-ζ|, |f'-1| < 1/8; M, |a| < 1/20; on S the inner values and r-derivatives of U, ω, Y and the value of k agree with those of the Kerr metric pulled back by f; ψ = 0 and p = 0 on S; p ≥ 0. Conclusion: there are coordinates (t,x,y,z) on R x R³ in which the inner metric on the unit ball and the Kerr metric, pulled back by a map f̃ with f̃ = f for 0.9 ≤ r ≤ 1.2, on the complement form one C¹ metric. It is smooth on both closed sides. Inside, G_ab = 8πT_ab with ε = p+ε_s, and u is smooth on the closed ball and tangent to S.

*Check.* The laws are holomorphic near the range of s, and L(0) = 0. The fields are smooth by Theorem E. The equations are 𝓕_1 = ... = 𝓕_5 = 0, multiplied by powers of e and ϖ and by R > 0. ∂_ϖY = 1+O(e²). f from (1.10): h is holomorphic for |ζ| < 1/c_1(K_0), and h_*' = (1-ζ⁻²)b_S for c_1(K_0) < |ζ| < 1/c_1(K_0). So H is bounded with its derivative for ½ < |ζ| < 2, it is odd with real coefficients, and |f-ζ|, |f'-1| ≤ Ce². The agreement on S is (S2), (S3), (S4), by (1.9), together with the choice of f for Y. ψ = 0 on S is (S1). p is covered by Lemma 8.1. So the conclusion holds.

### 8.3 One Kerr-Schild chart
**Lemma 8.2.** For small e there is a chart (T,X) on R x R³ in which the metric of Section 8.2 is C¹, smooth on the closed body, and equal outside the body to

  -dT²+dX²+(2Mr_B³/(r_B⁴+a²X_3²))(dT+(r_BX_1+aX_2)dX_1/(r_B²+a²)+(r_BX_2-aX_1)dX_2/(r_B²+a²)+X_3dX_3/r_B)².

*Proof.* Let c_K² = M²-a². For |W| ≥ 0.45 and small e the Weyl coordinates (Y_W,z_W) determine r_B = X_W+M, with X_W² = ½[𝓡²+c_K²+((𝓡²+c_K²)²-4c_K²z_W²)^{1/2}], 𝓡² = Y_W²+z_W², and cos θ_B = z_W/X_W, sin θ_B = Y_W(X_W²-c_K²)^{-1/2}. Put Δ_B(r') = r'²-2Mr'+a² and

  T = t+∫_1^{r_B}(2Mr'/Δ_B)dr', Φ = φ+∫_1^{r_B}(a/Δ_B)dr', X_1+iX_2 = (r_B+ia)e^{iΦ}sin θ_B, X_3 = r_Bcos θ_B.

This is the usual change from Boyer-Lindquist to Kerr-Schild coordinates. Compose it with f̃ on r ≥ 1. The result has the form T = t+h_2(x), X = Ψ(x). For 1 ≤ r ≤ 1.2, f̃ = f. The function f itself is holomorphic for ½ < |ζ| < 2 with f-ζ = O(e²). So with f in place of f̃ the same formulas define h_2 and Ψ for 0.8 ≤ r ≤ 1.2, not only for r ≥ 1. X_W = 𝓡+O(e²), Δ_B ≥ 0.1, and Im f = ϖ(1+O(e²)) with a smooth factor. So h_2 = O(e) and Ψ-id = O(e) in C² there, h_2 is smooth and rotation invariant, and Ψ is smooth and equivariant, also at the axis.
Let q̃(r) be smooth, 1 for r ≥ 0.9 and 0 for r ≤ 0.85. Replace h_2 by q̃h_2 and Ψ by id+q̃(Ψ-id) for r ≤ 1. Then h_2 and Ψ are smooth on R³. For small e, Ψ is a diffeomorphism of the ball r ≤ 1.2 onto its image, and Ψ maps {r ≥ 1} diffeomorphically onto the closed outside of the surface Ψ(S). So Ψ is a diffeomorphism of R³. (t,x) ↦ (t+h_2(x),Ψ(x)) is a smooth change of coordinates on R x R³. So the metric stays C¹ and stays smooth on the closed body, and outside it has the stated form. QED

### 8.4 Conclusion
Put 𝓑 = Ψ(closed unit ball), M = e, a = je. Items 1 to 4 of Theorem K follow from Sections 8.1 to 8.3: outside 𝓑, r_B ≥ 1-Ce > ½. The horizons of Kerr, if there are any, have r_B ≤ 2e, and the ring has r_B = 0, so both are absent. ε = p+ε_s ≥ ε_s > 0. For item 5, n_bu_φ = w_φ = c_0L(s) = c_0(λs+O(μ)), and s_0 = AyG(ρ) > 0 for y > 0, ρ < 1. So u_φ is not identically 0. The meridional part of u is Y⁻¹ε_ij∂_jψ/n_b with ψ = c_0(s_0+O(μ)), which is not constant, so it does not vanish identically either. For j < 0 replace φ by -φ. QED

## 9. What is proved, what is only computed, what is missing

**Proved here,** from (T1) to (T4) and the textbook facts below: Lemma 1.1, all statements of Sections 2 to 6, Theorem E, and Theorem K.

**Taken from `proof.md`, not proved again:** (T1) to (T4). If one of them were wrong, both proofs of Theorem K would fail. The numbers in Lemma 2.1 are evaluations of closed formulas.

**Textbook facts used without proof** (a source is named only where one was compared): the theorems of Hahn-Banach, Riesz (functionals on continuous functions are measures), Montel, Arzelà-Ascoli, Runge, Rouché, the open mapping theorem, the maximum principle, Cauchy's estimates; Peetre's lemma in the form stated in the proof of Lemma 4.6; the expansion of Gegenbauer polynomials in cosines (DLMF, 18.5.11); the index of a Fredholm operator is locally constant and does not change under compact perturbations; a compact simply connected Riemann surface is the sphere, and on it the additive splitting problem for a cover by two discs is solvable (on the plane this is Cauchy's integral over a curve in the overlap); solvability of the Dirichlet problem in the ball, and the bound |∇_xG(x,x')| ≤ C|x-x'|^{1-n} for its Green function; interior L^q and Schauder estimates; Whitney's theorem on even functions; the standard forms of the Kerr metric.

**Only computed** (`check_second.py`, output `check_second.out`; no step of the proof uses it):

- the identities (1.3), (1.7) and (1.8) (with Λ = 0) for a polynomial with random coefficients at one complex point, with residual 2·10⁻⁴⁰;
- the boundary forms (1.11) against the exact Kerr functions at four points of the complexified sphere; the deviations fall by a factor of at least 100 when e falls from 10⁻¹² to 10⁻¹⁴;
- formula (8.1) against (1.1) at 20 random points, and the Kerr-Schild form of Lemma 8.2 against the Boyer-Lindquist form at 8 random points;
- the geometry of Section 2 for one perturbed profile and one choice of the constants at 250 random points of N_K: no violation of the sector condition on H-paths, δ grows at the rate 2.0, and (1-|s|/K)/(δ+|ξ|²) ≥ 0.99;
- the leading part of Mom_{s_0} (A = 1). Lemma 4.3 and (4.5) predict how the highest coefficients of (β,ℓ) depend on those of (m_1,m_2) for large degree n, measured in units of E_*ⁿ. The prediction contains no fitted number.

| entry of the inverse | growth | predicted factor | n = 160 | extrapolated from n = 20, 40, 80, 160 |
|---|---|---|---|---|
| ℓ from m_2 | n^{1/2} | 1/(ϰ_2π^{1/2}) = 0.75768 | 0.75520 | 0.75768 |
| ℓ from m_1 | n^{-1/2} | (3/2)λ(1-ρ_*)/(ϰ_2π^{1/2}) = 3.7181 | 3.6407 | 3.7181 |
| β from m_1 | n^{1/2} | 1/(ϰ_1π^{1/2})+λG(ρ_*)·3.7181 = 77.714 | 76.655 | 77.713 |
| β from m_2 | n^{3/2} | λG(ρ_*)/(ϰ_2π^{1/2}) = 11.1189 | 11.1715 | 11.1189 |

These are the exponents of Theorem 4.1. The second row is the coupling through χ̇ and contributes to the third row at leading order.

Further tests of the estimates, on truncated problems at s_0 and at perturbed states, are described in Section 15 of `proof.md`. They found no violation. In particular the norm of the inverse in Theorem 4.1 stays between 107 and 125 for 50 to 300 coefficients if the domain moves with s, and it grows without a visible bound on a fixed disc.

**Missing.** This proof gives no value and no lower bound for e_0(j), because the constant in Theorem 4.1 comes from a compactness argument. The case of circular flow, other laws and larger M/R are not treated. There is no statement on stability or uniqueness. The text has not been refereed and has not been checked in Lean. The Lean proof for a = M uses another argument.
