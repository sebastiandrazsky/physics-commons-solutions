# A second proof for Bravais lattices

This proof treats the version of the theorem for Bravais lattices only (at most one charge per cell), with better
constants than `proof.md`. The strategy is the same (spheres, local limit, good patches). The estimates, the constants
and the argument that not every patch can be good were worked out separately from `proof.md`. `X` and `Φ` satisfy all
clauses of `IsEquilibrium` in `lean/Jellium/Defs.lean`. This text has not been refereed.

**Theorem.** There are `X ⊂ R^3` and `Φ : R^3 → R` such that `(X, Φ)` is an infinite equilibrium
configuration of jellium with background density 1 at chemical potential 0 (all clauses of `IsEquilibrium`),
`X` is relatively dense, `Φ ≥ 0` off `X`, `Φ` is bounded on `{dist(·,X) ≥ 1}`, and `X` is not an isometric
copy of a Bravais lattice.

### 1. The problem on the sphere

`S_n = {x ∈ R^4 : |x| = n}`, chordal distance, `μ = μ_n = 16πn²/3`. (This is the integral of `1/|x-y|` over
`S_n`: `∫_0^π 4πn³ sin²θ / (2n sin(θ/2)) dθ = 16πn²/3`. So `-μ` is the potential of a background of density
`-1`. The proof only uses the value of `μ`, not this remark.) For finite `X ⊂ S_n` let
`E(X) = ½ Σ_{x≠y} 1/|x-y| - μ|X|`.

*Minimizers exist.* `E(X) ≥ N(N-1)/(4n) - μN` for `|X| = N`, which tends to infinity, so only finitely many
`N` matter. For fixed `N` the energy is lower semicontinuous on the compact set `(S_n)^N` with value `+∞` at
coincidences, and finite somewhere. So a minimizer over all finite subsets exists. One point has energy
`-μ < 0 = E(∅)`, so it is not empty.

Fix a minimizer `X`. For `z ∉ X` put `U(z) = Σ_{y∈X} 1/|z-y| - μ`, and for `x ∈ X` let `U_x` be the same sum
without `y = x`. Adding and removing one point gives

(1) `U(z) ≥ 0` for `z ∈ S_n \ X`,  (2) `U_x(x) ≤ 0` for `x ∈ X`.

*Chart.* Let `a ∈ S_n`, let `T : R^3 → a^⊥` be a linear isometry, `m(ξ) = (1+|ξ|²/4n²)^{1/2}`, and `Ψ` the inverse
stereographic projection with `Ψ(0) = a`. With `|ξ| = 2n tan(θ/2)`, where `θ` is the angle from `a`:

(3) `|Ψ(ξ)-Ψ(η)| = |ξ-η| / (m(ξ)m(η))`, `|Ψ(ξ)-a| = |ξ|/m(ξ)`, `|Ψ(ξ)+a| = 2n/m(ξ)`.

Only `-a` is missed by `Ψ`. Hence

(4) `P(ξ) := (U(Ψ(ξ))+μ)/m(ξ) - μ = Σ_{η ∈ Ψ^{-1}(X)} m(η)/|ξ-η| + c - μ`, with `c = 1/(2n)` if `-a ∈ X`, else `0`.

So `P` is an ordinary harmonic function away from the points `η`, and superharmonic everywhere. Also

(5) `U∘Ψ = mP + μ(m-1)`, `P = (U∘Ψ)/m - μ(1-1/m)`,
(6) `0 ≤ μ(1-1/m) ≤ μ(m-1) = (4π/3)|ξ|²/(m+1) ≤ (2π/3)|ξ|²`.

### 2. Uniform estimates

**Separation: `|x-y| ≥ 1/5` for distinct `x, y ∈ X`, `n ≥ 1`.** Let `d = |x-y| ≤ 1`. Chart at `x`; `y = Ψ(η)`, and
`m(η) = (1-d²/4n²)^{-1/2} < 1.16`. Let `V` be the potential of `X \ {x,y}` minus `μ`; by (2), `V(x) + 1/d ≤ 0`.
Let `Q = (V∘Ψ+μ)/m - μ`, superharmonic with `Q(0) = V(x) ≤ -1/d`. Average over `|ξ| = 1`. By (1), (5), (6),
`P ≥ -2π/3` there. By Newton's theorem the average of `P = Q + 1/|ξ| + m(η)/|ξ-η|` is at most
`-1/d + 1 + 1.16/max(1,|η|) ≤ -1/d + 2.16`. So `1/d ≤ 2.16 + 2π/3 < 5`.

**Upper bound: `U(z) ≤ 41 + 2/dist(z,X)` for all `z ∈ S_n \ X`, `n ≥ 1`; and `U ≤ 41` where `dist(z,X) ≥ 1/10`.**
Take `x ∈ X`, chart at `x`. By separation and (3) all other charges have `|η| ≥ 1/5`, so `H = P - 1/|ξ|` is
harmonic in `B(0,1/5)`, and `H(0) = U_x(x) ≤ 0`. By (1), (5), (6), `H ≥ -(2π/3)|ξ|² - 1/|ξ|`, and the minimum
principle on spheres `|ξ| = t ↑ 1/5` gives `H ≥ -6` in `B(0,1/5)`. Harnack's inequality for `H + 6 ≥ 0`
(factor `s(s+ρ)/(s-ρ)² = 6` for `ρ = s/2`) gives `H ≤ 30` for `|ξ| ≤ 1/10`. By (5) and (6)

`U ≤ m(30 + 1/|ξ|) + 0.03 ≤ 31 + 2/|ξ| ≤ 31 + 2/|Ψ(ξ)-x|` for `|ξ| ≤ 1/10`, and `U ≤ 41` for `|ξ| = 1/10`.

Let `ρ_n = (1/10)/m(1/10)` be the chordal radius of `|ξ| = 1/10`, and `K = {z ∈ S_n : |z-x| ≥ ρ_n for all x ∈ X}`,
compact. If `K` is not empty let `U` have its maximum `M ≥ 0` over `K` at `z*`. If `|z*-x| > ρ_n` for all `x`,
use the chart at `z*`: for small `|ξ| > 0`, `P(ξ) ≤ M/m - μ(1-1/m) < M = P(0)`, against the mean value property.
So `|z*-x| = ρ_n` for some `x` and `M ≤ 41`. Outside `K` some `x` has `|z-x| < ρ_n`, and the first bound applies.

**Covering: for `n ≥ 6` every `z ∈ S_n` has a charge within chordal distance 6.** If not, use the chart at `z`.
All charges have `|η| > 6`, so `P` is harmonic in `B(0,6)` and `P(0) = U(z) ≥ 0`. Put `t = 5.9 ≤ n`. For `|ξ| = t` the
point `Ψ(ξ)` is within `t` of `z`, hence at distance at least `1/10` from `X`, so `P(ξ) ≤ 41 - μ(1-1/m(t))`.
With `τ = t²/4n² ≤ 1/4`, `1-(1+τ)^{-1/2} ≥ (τ/2)(5/4)^{-3/2} ≥ 0.35 τ`, so `μ(1-1/m(t)) ≥ (4π/3)(0.35)t² > 51`.
The average of `P` over `|ξ| = t` is then negative, but it equals `P(0) ≥ 0`. Contradiction.

### 3. The local limit

Let `n_k → ∞`, `X_k` minimizers, `a_k ∈ X_k`, `T_k` isometries onto `a_k^⊥`, with charts `Ψ_k`, factors `m_k`, potentials
`U_k`, `P_k`, and `Y_k = Ψ_k^{-1}(X_k) ∋ 0`. By (3) `Y_k` is 1/5-separated. After passing to a subsequence, `Y_k`
converges locally to a 1/5-separated set `X_∞ ∋ 0`: for each ball `B` with `∂B ∩ X_∞ = ∅` the points of `Y_k` in
`B` correspond one to one to `X_∞ ∩ B` for large `k`, and converge to them.

*Relatively dense, infinite.* For `p ∈ R^3` take `y_k ∈ X_k` with `|Ψ_k(p)-y_k| ≤ 6`. Then `|y_k-a_k| ≤ |p|+6`, so
`y_k = Ψ_k(η_k)` with `η_k` bounded, and `|p-η_k| = m_k(p)m_k(η_k)|Ψ_k(p)-y_k| ≤ 6+o(1)`. So `dist(p,X_∞) ≤ 6`.

*Potentials.* Choose `R_j → ∞` with `∂B(0,R_j) ∩ X_∞ = ∅`. For large `k` all points of `Y_k` stay at distance
`≥ c_j > 0` from `∂B(0,R_j)`. By (3) the chordal distance from `Ψ_k(ξ)`, `|ξ| = R_j`, to `X_k` is then at least
`c_j/2` for large `k` (charges with bounded `η` by `m_k → 1`; the others, and `-a_k`, are far from `a_k`). By (1), the
upper bound and (5), (6), `|P_k|` is bounded on `∂B(0,R_j)` uniformly in `k`. So

`h_{k,j} = P_k - Σ_{η∈Y_k, |η|<R_j} m_k(η)/|·-η|`

is harmonic in `B(0,R_j)` and bounded uniformly in `k`, by the maximum principle. By compactness of bounded
harmonic functions and a diagonal subsequence, `h_{k,j} → h_j` locally uniformly in `B(0,R_j)` for each `j`, with
`h_j` harmonic. Since `μ_k(m_k-1) → (2π/3)|ξ|²` locally uniformly by (6), for `ξ ∈ B(0,R_j) \ X_∞`

(7) `U_k(Ψ_k(ξ)) → Φ(ξ) := h_j(ξ) + Σ_{x∈X_∞, |x|<R_j} 1/|ξ-x| + (2π/3)|ξ|²`.

The left side does not depend on `j`, so `Φ` is well defined. For `x ∈ X_∞` let `Φ(x)` be the same expression
without the term `1/|ξ-x|`, at `ξ = x`.

*Clauses.* Continuity off `X_∞`, the finite-part clause and local integrability are read off (7). For a test
function `φ` with support in `B(0,R_j)`: `∫h_jΔφ = 0`, `-∫Δφ/|·-x| = 4πφ(x)`, `∫|ξ|²Δφ = 6∫φ`, so
`-∫ΦΔφ = 4π(Σ_{x∈X_∞}φ(x) - ∫φ)`. Taking limits in (1) and the upper bound: `0 ≤ Φ ≤ 41 + 2/dist(·,X_∞)` off `X_∞`.

*Stability.* Let `D` be bounded, `P = X_∞ ∩ D`, `Y ⊂ D` finite, `D ⊂ B(0,R_j)`. Let `P_k ⊂ Y_k` be the points converging
to `P`. The points of `Y` are not in `X_∞ \ P`, so for large `k` they are not in `Y_k \ P_k`. Compare `X_k` with
`(X_k \ Ψ_k(P_k)) ∪ Ψ_k(Y)`:

`½Σ_{p≠p'∈P_k}1/|Ψ_kp-Ψ_kp'| + Σ_{p∈P_k}V_k(p) ≤ ½Σ_{y≠y'∈Y}1/|Ψ_ky-Ψ_ky'| + Σ_{y∈Y}V_k(y)`,

`V_k = m_k(h_{k,j} + Σ_{η∈Y_k\P_k, |η|<R_j} m_k(η)/|·-η|) + μ_k(m_k-1)`

(the potential of all charges not in `P_k`, minus `μ_k`). `V_k` converges uniformly near each point of
`B(0,R_j) \ (X_∞\P)` to `V = h_j + Σ_{x∈X_∞\P, |x|<R_j} 1/|·-x| + (2π/3)|·|²`, and on `D` this is
`outerPotential X_∞ Φ D` (at points of `P` by the finite-part convention). With (3) and `m_k → 1` the limit is the
stability clause with `μ = 0`. The number of points in `Y` is free, as required.

So **every local limit has all properties claimed in the theorem except possibly the last one.**

### 4. Not every local limit is a lattice copy

Suppose every local limit from section 3 is an isometric copy of a lattice. Put `δ = 1/5`, `R = 6`.

**Good patches.** *For all `r, ε > 0` there is `n_1` such that for `n ≥ n_1`, every minimizer `X` on `S_n` and every
`a ∈ X`, there is a lattice `Λ_a` of rank 3 in `a^⊥` with nonzero vectors of length `≥ δ` and covering radius `≤ R`,
such that every `v ∈ Λ_a` with `|v| ≤ r` has an `x ∈ X` with `|x-a-v| < ε`, and every `x ∈ X` with `|x-a| ≤ r` has a
`v ∈ Λ_a` with `|x-a-v| < ε`.* If not, there are `r, ε` and a sequence of bad patches with `n_k → ∞`. A subsequence
has a local limit `X_∞ = f(L)`, `f` an isometry, `L` a lattice. As `0 = f(l)` for some `l ∈ L`, the map
`g(v) = f(v+l)` is an isometry fixing 0, so it is linear, and `X_∞ = g(L)` is a lattice. By section 3 it has the
bounds `δ, R`. Because `Ψ_k(ξ)-a_k-T_kξ → 0` uniformly for bounded `ξ`, `Λ = T_k(X_∞)` makes the patch at `a_k` good for
large `k`. Contradiction.

**Two facts about a lattice `Λ` with bounds `δ, R`.** (i) Vectors of length `≤ 2R` generate `Λ`: walk along the segment
from 0 to `v` in small steps and take a lattice point within `R` of each step; consecutive ones differ by at most
`2R + small`, and lengths in `Λ` are discrete. (ii) `Λ` has a basis with `|b_i| ≤ 6R = 36`: by (i) there are independent
`v_1,v_2,v_3 ∈ Λ` of length `≤ 2R`; choose `b_i ∈ Λ ∩ span(v_1..v_i)` generating the quotient by
`Λ ∩ span(v_1..v_{i-1})`; its `v_i`-coefficient can be taken in `(0,1]`, and subtracting integer multiples of the
earlier `v_j` brings the others into `[-1,1]`. If `v = Σk_ib_i` then Cramer's rule and covolume `≥ (4π/3)(δ/2)³` give
`|k_i| ≤ C_1|v|` with an absolute `C_1`.

Now fix `ε = 1/100` and `r = 3·C_1·60·36 + 100`, take `n ≥ max(n_1(r,ε), 1000)` and a minimizer `X` on `S_n`.

**Labels.** For `a, x ∈ X`, `|x-a| ≤ r`, let `λ_a(x)` be the `v ∈ Λ_a` with `|x-a-v| < ε`; unique, as `2ε < δ`. For
`v ∈ Λ_a`, `|v| ≤ r-1`, there is exactly one `x` with `λ_a(x) = v`, since `X` is 1/5-separated.

**Changes of label are affine.** Let `a, b ∈ X`, `|a-b| < 14`. For `v ∈ Λ_b`, `|v| ≤ r-16`, put `F(v) = λ_a(x)` where
`λ_b(x) = v`. Then `|F(v) - v - (b-a)| < 2ε`. So for `v, v+u, v', v'+u` in this range the lattice vector
`F(v+u)-F(v)-F(v'+u)+F(v')` has length `< 8ε < δ` and vanishes. Walking from 0 to `v`, `|v| ≤ 60`, by steps `±b_i` of the
basis in (ii) stays in the range, so on `|v| ≤ 60` `F` agrees with the affine map
`σ_ab : Λ_b → Λ_a`, `σ_ab(Σk_ib_i) = F(0) + Σk_i(F(b_i)-F(0))`. In particular `σ_ab(0) = λ_a(b)` and `σ_aa = id`.

*Cocycle.* If `a, b, c ∈ X` have mutual distances `< 14` then `σ_ab σ_bc = σ_ac`. The four charges with `c`-labels 0 and
a basis of `Λ_c` as in (ii) have labels of length at most 51 from `b`, so both sides send their `c`-labels to
their `a`-labels, and an affine map is determined by these four values. With `c = a`: the `σ_ab` are bijections.

**Trivialization.** The caps `W_a = {p ∈ S_n : |p-a| < 7}`, `a ∈ X`, are open and connected, and cover `S_n` by the covering
estimate. If `W_a ∩ W_b ≠ ∅` then `|a-b| < 14`. Let `G` be the discrete group of affine bijections of `Z^3`, choose
isomorphisms `β_a : Z^3 → Λ_a`, and let `g_ab = β_a^{-1}σ_abβ_b ∈ G`. Then `g_ab g_bc = g_ac` whenever
`W_a ∩ W_b ∩ W_c ≠ ∅`. Gluing the `W_a × G` with `(p, b, g) ~ (p, a, g_ab g)` gives a covering space of `S_n`. As `S_n` is
homeomorphic to `S^3`, it is simply connected (and locally path connected), so the covering has a global
continuous section. On the connected set `W_a` it is `p ↦ (p, a, h_a)` with a constant `h_a`, and `h_a = g_ab h_b` on
overlaps. Put `φ_a = h_a^{-1}β_a^{-1} : Λ_a → Z^3`, an affine bijection. Then `φ_a σ_ab = φ_b` if `W_a ∩ W_b ≠ ∅`.

**Contradiction.** Let `f(a) = φ_a(0) ∈ Z^3` for `a ∈ X`. If `W_a ∩ W_b ≠ ∅` then
`f(b) = φ_b(0) = φ_a(σ_ab(0)) = φ_a(λ_a(b))`. Since `X` is finite and not empty, choose `a` with the first coordinate of
`f(a)` maximal. Write `φ_a(v) = f(a) + M_a v` with `M_a : Λ_a → Z^3` a group isomorphism. By (i) some `v ∈ Λ_a` with
`|v| ≤ 12` has `(M_a v)_1 ≠ 0`, and after a sign change `(M_a v)_1 ≥ 1`. There is `b ∈ X` with `λ_a(b) = v`,
`|a-b| < 12.01`; the midpoint of the short arc from `a` to `b` is within 7 of both (as `n ≥ 1000`), so
`W_a ∩ W_b ≠ ∅` and `f(b)_1 = f(a)_1 + (M_a v)_1 > f(a)_1`. This contradicts the choice of `a`. ∎

So some local limit is not a lattice copy, and with section 3 the theorem is proved.

Outside results used: Newton's theorem, the mean value property, maximum principle, Harnack's inequality and
compactness for harmonic functions, `-Δ(1/|x|) = 4πδ_0`, an isometry of `R^3` fixing 0 is linear, `S^3` is simply
connected, and coverings of simply connected, locally path connected spaces are trivial.
