import Mathlib
import KerrSource.Geometry.Spin

/-! # The exact rows over an arbitrary commutative algebra

The equations of `Data.Solves`, written for the scaled unknowns, are polynomials in a formal `e` whose low coefficients vanish.
`dval k` divides by `e^k`. The exponential and the inverse are replaced by finite sums with `K` terms; for a nilpotent argument, and
for `K → ∞` in a Banach algebra, they are exact. -/

open Polynomial

namespace KerrPerfectFluid

namespace ExA

set_option linter.unusedVariables false

noncomputable section

variable [Spin]

/-! ## The truncated exponential remainder and inverse, and the rows, over any commutative algebra -/

/-- `Σ_{k<K} x^k/(k+3)!`; for `K = ∞` this is `(exp x - 1 - x - x²/2)/x³`. -/
def tE {B : Type*} [CommRing B] [Algebra ℝ B] (K : ℕ) (x : B) : B := ∑ k ∈ Finset.range K, (1 / (k + 3).factorial : ℝ) • x ^ k
/-- `Σ_{k<K} (-x)^k`; for `K = ∞` this is `1/(1+x)`. -/
def tI {B : Type*} [CommRing B] (K : ℕ) (x : B) : B := ∑ k ∈ Finset.range K, (-x) ^ k

section rows

variable {B : Type*} [CommRing B] [Algebra ℝ B]

/-- `exp x`, when `w` is the value of the remainder. -/
def xp (x : B[X]) (w : B) : B[X] := 1 + x + (1 / 2 : ℝ) • x ^ 2 + C w * x ^ 3
/-- `P ↦` value at `e` of `X^{-k} P`. -/
def dval (k : ℕ) (P : B[X]) (e : B) : B := ((divX^[k]) P).eval e

/-- Everything that occurs in the interior rows. `U = e U0 + e² U1 + e³ u`, `R = 1 + e² bh`, `k = e² kh`; `g..` are the products
`∇·∇`, `y.` the `∂_y`, `L.` the values of `Lap`. `L1 = L(s)/s`, `Lp = L'(s)`, `Q`, `Qp`, `J`, `I2` belong to the laws. -/
structure IA (B : Type*) where
  (e cs y U0 U1 u bh kh al ch L1 Lp Q Qp J I2 th : B)
  (gaU0 gaU1 gau gab gbU0 gbU1 gbu gcb g00 g01 g0u g11 g1u guu Gya Gyc yU0 yU1 yu yb : B)
  (LU0 LU1 Lu Lb Lk La Lc : B)

namespace IA

variable (K : ℕ) (x : IA B)

def up : B[X] := C x.U0 + X * C x.U1 + X ^ 2 * C x.u
def upv : B := x.U0 + x.e * x.U1 + x.e ^ 2 * x.u
def sg : B[X] := 1 - C (algebraMap ℝ B (16 / 5)) * X
def q0 : B[X] := xp (-X) (tE K (-x.e)) * (1 + X ^ 3 * C x.th)
def q : B[X] := x.q0 K + X ^ 2 * C x.Q
def I1 : B[X] := x.q0 K + X ^ 2 * C x.J
def Fi : B[X] := xp (-2 * X * x.up) (tE K (-2 * x.e * x.upv))
def F : B[X] := xp (2 * X * x.up) (tE K (2 * x.e * x.upv))
def k2 : B[X] := xp (2 * X ^ 2 * C x.kh) (tE K (2 * x.e ^ 2 * x.kh))
def D : B[X] := 1 + X ^ 2 * C x.bh
def Di : B[X] := 1 - X ^ 2 * C (x.bh * tI K (x.e ^ 2 * x.bh))
def A1 : B[X] := C (x.ch * x.L1) - X * C (x.cs * x.al) * x.q K
def A2 : B[X] := C (x.ch * x.I2) - X * C (x.cs * x.al) * x.I1 K
/-- `(m/F) S_tt`. -/
def St : B[X] := 3 * X * sg * x.k2 K * (2 * x.q K ^ 2 * x.Fi K ^ 2 - x.Fi K
  - 24 * X ^ 3 * C (x.y * x.ch ^ 2) * x.I1 K ^ 2 * x.Fi K ^ 2 * x.Di K ^ 2)
def P5 : B[X] := X * C x.LU0 + X ^ 2 * C x.LU1 + X ^ 3 * C x.Lu + X ^ 2 * (X * C x.gbU0 + X ^ 2 * C x.gbU1 + X ^ 3 * C x.gbu) * x.Di K
  + C (algebraMap ℝ B (1 / 2)) * X ^ 4 * x.F K ^ 2 * C x.Gya * x.Di K ^ 2 - x.St K
def P4 : B[X] := 2 * X ^ 2 * C x.Lk - 2 * x.St K + C (algebraMap ℝ B (1 / 2)) * X ^ 4 * x.F K ^ 2 * C x.Gya * x.Di K ^ 2
  + 2 * X ^ 2 * (C x.g00 + 2 * X * C x.g01 + X ^ 2 * C x.g11 + 2 * X ^ 2 * C x.g0u + 2 * X ^ 3 * C x.g1u + X ^ 4 * C x.guu)
  + 6 * X ^ 3 * C x.Gyc * x.Di K ^ 2 + 6 * X * sg * x.k2 K * x.q K ^ 2 * x.Fi K ^ 2
  - 6 * X ^ 3 * x.k2 K * C x.y * x.A1 K ^ 2 * x.Di K ^ 2
  - 216 * X ^ 4 * sg * x.k2 K * C (x.y * x.ch ^ 2) * x.I1 K ^ 2 * x.Fi K ^ 2 * x.Di K ^ 2
  + 216 * X ^ 6 * x.k2 K * C (x.y ^ 2 * x.ch ^ 2) * x.A2 K ^ 2 * x.Di K ^ 4
def P3 : B[X] := X ^ 2 * C x.Lb + x.D * x.k2 K * (-6 * X * sg * x.q K ^ 2 * x.Fi K ^ 2 + 6 * X ^ 3 * C x.y * x.A1 K ^ 2 * x.Di K ^ 2)
  + 6 * X * sg * x.D * x.k2 K * x.Fi K + 72 * X ^ 4 * sg * x.k2 K * C (x.y * x.ch ^ 2) * x.I1 K ^ 2 * x.Fi K ^ 2 * x.Di K
  - 72 * X ^ 6 * x.k2 K * C (x.y ^ 2 * x.ch ^ 2) * x.A2 K ^ 2 * x.Di K ^ 3
def P2 : B[X] := C x.La + 4 * X * (C x.gaU0 + X * C x.gaU1 + X ^ 2 * C x.gau) - X ^ 2 * C x.gab * x.Di K
  + 4 * C x.al * (4 * X * (C x.yU0 + X * C x.yU1 + X ^ 2 * C x.yu) - X ^ 2 * C x.yb * x.Di K)
  + x.k2 K * x.Fi K ^ 2 * (-12 * C (x.cs * x.ch * x.L1) * x.q K + 12 * X * sg * x.q K ^ 2 * C x.al
    + 144 * X ^ 3 * C (x.cs * x.y * x.ch ^ 2) * x.I1 K * x.A2 K * x.Di K ^ 2)
def P1 : B[X] := C x.Lc - X ^ 2 * C x.gcb * x.Di K - 4 * X ^ 2 * C (x.ch * x.yb) * x.Di K
  + x.k2 K * (-x.D ^ 2 * sg * x.q K * C x.Qp * x.Fi K ^ 2 + x.A1 K * (C x.Lp - X ^ 3 * C (x.cs * x.y * x.al * x.Qp))
    + 12 * X * sg * x.q K * C x.ch * x.I1 K * x.Fi K ^ 2 - 12 * X ^ 3 * C (x.y * x.ch) * x.A1 K * x.A2 K * x.Di K ^ 2)
/-- The five rows, divided by the right power of `e`. -/
def rows : Fin 5 → B := ![dval 0 (x.P1 K) x.e, dval 0 (x.P2 K) x.e, dval 2 (x.P3 K) x.e, dval 2 (x.P4 K) x.e, dval 3 (x.P5 K) x.e]

end IA

/-- Everything on `S`. `f(ζ) = ζ p1`, `f(η) = η p2`, `f'(ζ) = q1`, `f'(η) = q2` with `p1 = 1 + e² p1'` and so on; `(f(ζ) f(η))^{1/2}
= 1 + e² rr`; `Y/ϖ = 1 + e² (1/2 + bh)` with `V`-derivative `e² (1/4 + Vbh)`. -/
structure BA (B : Type*) where
  (e cs T Ti p1' p2' q1' q2' rr bh Vbh u Vu ka al Va Xx th : B)

namespace BA

variable (K : ℕ) (x : BA B)

def p1 : B[X] := 1 + X ^ 2 * C x.p1'
def p2 : B[X] := 1 + X ^ 2 * C x.p2'
def q1 : B[X] := 1 + X ^ 2 * C x.q1'
def q2 : B[X] := 1 + X ^ 2 * C x.q2'
def ro : B[X] := 1 + X ^ 2 * C x.rr
def hf (c : ℝ) : B[X] := C (algebraMap ℝ B c)
/-- `P²`, `y Q²` for `f = P + i ϖ Q`. -/
def Psq : B[X] := hf (1 / 4) * (C x.Ti * x.p1 ^ 2 + 2 * x.p1 * x.p2 + C x.T * x.p2 ^ 2)
def yQ2 : B[X] := -hf (1 / 4) * (C x.Ti * x.p1 ^ 2 - 2 * x.p1 * x.p2 + C x.T * x.p2 ^ 2)
def Q : B[X] := 1 + X ^ 2 * (hf (1 / 2) + C x.bh)
def VQ : B[X] := X ^ 2 * (hf (1 / 4) + C x.Vbh)
/-- `t = ro²`, `kj = j² - 1`, `Z = ro⁻² (ro⁴ + X² kj P²)` on `S`; `S1 = Z V(ro²)`, `VP = V(P²)`, `Vy = V(y Q²)`. -/
def t : B[X] := x.ro ^ 2
def E : B[X] := x.t + X ^ 2 * hf (Spin.j ^ 2 - 1)
def Z : B[X] := 2 * x.t + X ^ 2 * hf (Spin.j ^ 2 - 1) - x.p1 * x.p2
def VP : B[X] := hf (1 / 2) * (C x.Ti * x.p1 + x.p2) * x.q1
def Vy : B[X] := -hf (1 / 2) * (C x.Ti * x.p1 - x.p2) * x.q1
def S1 : B[X] := x.t * x.q1 * x.p2 + X ^ 2 * hf (Spin.j ^ 2 - 1) * x.VP
def N : B[X] := x.t ^ 2 - X ^ 2 * x.t + X ^ 2 * hf (Spin.j ^ 2) * x.Psq
def D : B[X] := x.t * (x.ro + X) ^ 2 + X ^ 2 * hf (Spin.j ^ 2) * x.Psq
/-- `Z V(N)`, `Z V(D)`. -/
def VN : B[X] := (2 * x.t - X ^ 2) * x.S1 + X ^ 2 * hf (Spin.j ^ 2) * x.VP * x.Z
def VD : B[X] := (2 * x.t + 3 * X * x.ro + X ^ 2) * x.S1 + X ^ 2 * hf (Spin.j ^ 2) * x.VP * x.Z
def N2 : B[X] := x.E ^ 2 - X ^ 2 * hf (Spin.j ^ 2) * x.yQ2
def Fs : B[X] := xp (-2 * X + 2 * X ^ 3 * C x.u) (tE K (-2 * x.e + 2 * x.e ^ 3 * x.u))
def Fsi : B[X] := xp (2 * X - 2 * X ^ 3 * C x.u) (tE K (2 * x.e - 2 * x.e ^ 3 * x.u))
def y : B := algebraMap ℝ B (1 / 4) * (2 - x.T - x.Ti)
def rowr : B[X] := x.t * (2 * C x.rr + X ^ 2 * C (x.rr ^ 2) - C (x.p1' + x.p2') - X ^ 2 * C (x.p1' * x.p2'))
  + hf (Spin.j ^ 2 - 1) * (x.t - x.Psq)
def rowα : B[X] := C x.al * x.N2 + 2 * hf Spin.j * (x.ro + X) * x.Q ^ 2
def rowVα : B[X] := x.ro * x.Z * C x.Va * x.N2 + x.ro * C x.al * (2 * x.E * x.S1 - X ^ 2 * hf (Spin.j ^ 2) * x.Vy * x.Z)
  + 2 * hf Spin.j * (hf (1 / 2) * x.S1 * x.Q ^ 2 + 2 * (x.ro + X) * x.ro * x.Z * x.Q * x.VQ)
def rowF : B[X] := x.Fs K * x.D - x.N
def rowVF : B[X] := x.Z * (X + 2 * X ^ 3 * C x.Vu) * x.Fs K * x.D + x.Fs K * x.VD - x.VN - X ^ 3 * x.rowr
def rowκ : B[X] := xp (2 * X ^ 2 * (hf (1 / 2) + C x.ka)) (tE K (2 * x.e ^ 2 * (algebraMap ℝ B (1 / 2) + x.ka))) * (x.t ^ 2 + X ^ 2 * hf (Spin.j ^ 2 - 1) * x.Psq)
  - x.N * x.q1 * x.q2
/-- `p = 0`, multiplied by `cs²`, without the term with `X`. -/
def rowp : B[X] := IA.sg * ((xp (-X) (tE K (-x.e)) * (1 + X ^ 3 * C x.th)) ^ 2 * (x.Fsi K
  - X ^ 4 * x.Fs K * C (x.y * x.al ^ 2) * (1 - X ^ 2 * C ((algebraMap ℝ B (1 / 2) + x.bh)
    * tI K (x.e ^ 2 * (algebraMap ℝ B (1 / 2) + x.bh)))) ^ 2) - 1)
/-- The factor of `y X²`: `1/(m R²)` on `S`. -/
def mRi : B := (x.Fs K).eval x.e * (xp (-2 * X ^ 2 * (hf (1 / 2) + C x.ka)) (tE K (-2 * x.e ^ 2 * (algebraMap ℝ B (1 / 2) + x.ka)))).eval x.e
  * (1 - x.e ^ 2 * (algebraMap ℝ B (1 / 2) + x.bh) * tI K (x.e ^ 2 * (algebraMap ℝ B (1 / 2) + x.bh))) ^ 2
/-- The seven rows on `S`; the last one uses `e = μ² ε'`, `ε' = 5/8 - 5/16 μ²`. -/
def rows (ep : B) : Fin 7 → B := ![dval 0 x.rowr x.e, dval 0 x.rowα x.e, dval 0 x.rowVα x.e, dval 3 (x.rowF K) x.e,
  dval 3 (x.rowVF K) x.e, dval 2 (x.rowκ K) x.e, ep * dval 3 (x.rowp K) x.e - x.y * x.Xx ^ 2 * x.mRi K]

end BA

/-! ## Leading parts -/

namespace IA

/-- The values that belong to the explicit part of the metric; `r` is `ρ`. -/
structure Std (x : IA B) (r : B) : Prop where
  U0 : 2 * x.U0 = r - 3
  U1 : 20 * x.U1 = 18 * r - 9 * r ^ 2 - 9
  LU0 : x.LU0 = 3
  LU1 : 5 * x.LU1 = 27 - 45 * r
  g00 : x.g00 = r
  g01 : 5 * x.g01 = 9 * r * (1 - r)
/-- The coefficients of `e^0, e^0, e^2, e^2, e^3`, with `cs = 1`. -/
def lead (x : IA B) (r : B) : Fin 5 → B := ![x.Lc + x.ch * x.L1 * x.Lp - x.Qp, x.La - 12 * x.ch * x.L1, x.Lb + 6 * r - 6,
  2 * x.Lk + 8 * r - 6, x.Lu - 12 * x.Q + x.gbU0 - 6 * x.kh + algebraMap ℝ B (27 / 5) + algebraMap ℝ B (132 / 5) * r
    - algebraMap ℝ B (93 / 5) * r ^ 2]
/-- Change of the algebra. -/
def map {B' : Type*} (φ : B → B') (x : IA B) : IA B' :=
  ⟨φ x.e, φ x.cs, φ x.y, φ x.U0, φ x.U1, φ x.u, φ x.bh, φ x.kh, φ x.al, φ x.ch, φ x.L1, φ x.Lp, φ x.Q, φ x.Qp, φ x.J, φ x.I2, φ x.th,
   φ x.gaU0, φ x.gaU1, φ x.gau, φ x.gab, φ x.gbU0, φ x.gbU1, φ x.gbu, φ x.gcb, φ x.g00, φ x.g01, φ x.g0u, φ x.g11, φ x.g1u, φ x.guu,
   φ x.Gya, φ x.Gyc, φ x.yU0, φ x.yU1, φ x.yu, φ x.yb, φ x.LU0, φ x.LU1, φ x.Lu, φ x.Lb, φ x.Lk, φ x.La, φ x.Lc⟩
/-- `p` holds for all entries except the last seven (the values of `Lap`). -/
def All (p : B → Prop) (x : IA B) : Prop :=
  (p x.y ∧ p x.U0 ∧ p x.U1 ∧ p x.u ∧ p x.bh ∧ p x.kh ∧ p x.al ∧ p x.ch ∧ p x.L1 ∧ p x.Lp ∧ p x.Q ∧ p x.Qp ∧ p x.J ∧ p x.I2 ∧ p x.th) ∧
  (p x.gaU0 ∧ p x.gaU1 ∧ p x.gau ∧ p x.gab ∧ p x.gbU0 ∧ p x.gbU1 ∧ p x.gbu ∧ p x.gcb ∧ p x.g00 ∧ p x.g01 ∧ p x.g0u ∧ p x.g11 ∧
    p x.g1u ∧ p x.guu ∧ p x.Gya ∧ p x.Gyc ∧ p x.yU0 ∧ p x.yU1 ∧ p x.yu ∧ p x.yb)
/-- The entries that occur in rows 2, 3, 5 (no derivative of a law, no first-order expression of `χ`). -/
def All' (p : B → Prop) (x : IA B) : Prop :=
  (p x.y ∧ p x.U0 ∧ p x.U1 ∧ p x.u ∧ p x.bh ∧ p x.kh ∧ p x.al ∧ p x.ch ∧ p x.L1 ∧ p x.Q ∧ p x.J ∧ p x.I2 ∧ p x.th) ∧
  (p x.gaU0 ∧ p x.gaU1 ∧ p x.gau ∧ p x.gab ∧ p x.gbU0 ∧ p x.gbU1 ∧ p x.gbu ∧ p x.g00 ∧ p x.g01 ∧ p x.g0u ∧ p x.g11 ∧
    p x.g1u ∧ p x.guu ∧ p x.Gya ∧ p x.yU0 ∧ p x.yU1 ∧ p x.yu ∧ p x.yb)

end IA

namespace BA

def lead (x : BA B) : Fin 7 → B :=
  let c : ℝ → B := algebraMap ℝ B
  ![2 * x.rr - x.p1' - x.p2' + c (Spin.j ^ 2 - 1) * (c (1 / 4) * (2 - x.T - x.Ti)), x.al + 2 * c Spin.j, x.Va + 2 * x.al + c Spin.j,
    2 * x.u - 2 * x.rr - c (1 / 3) - c (1 / 2) * (x.T + x.Ti) - c (Spin.j ^ 2 - 1) * (c (1 / 2) * (x.T + x.Ti + 2)),
    2 * x.Vu + 4 * x.u - x.rr - x.p2' - x.q1' - c (1 / 6) + c (1 / 4) * x.T - c (3 / 4) * x.Ti
      + c (Spin.j ^ 2 - 1) * (c (1 / 2) * (x.T - 2 * x.Ti - 1)),
    2 * x.ka - x.q1' - x.q2' + c (3 / 2) - c (1 / 4) * (x.T + x.Ti),
    c (5 / 4) * (x.th - x.u) - x.y * x.Xx ^ 2]
def map {B' : Type*} (φ : B → B') (x : BA B) : BA B' :=
  ⟨φ x.e, φ x.cs, φ x.T, φ x.Ti, φ x.p1', φ x.p2', φ x.q1', φ x.q2', φ x.rr, φ x.bh, φ x.Vbh, φ x.u, φ x.Vu, φ x.ka, φ x.al, φ x.Va,
   φ x.Xx, φ x.th⟩
/-- All entries; and all entries that occur in rows 0 to 4 (neither `q2'`, nor `ka`, nor `X`). -/
def All (p : B → Prop) (x : BA B) : Prop := p x.T ∧ p x.Ti ∧ p x.p1' ∧ p x.p2' ∧ p x.q1' ∧ p x.q2' ∧ p x.rr ∧ p x.bh ∧ p x.Vbh ∧ p x.u ∧
  p x.Vu ∧ p x.ka ∧ p x.al ∧ p x.Va ∧ p x.Xx ∧ p x.th
def All' (p : B → Prop) (x : BA B) : Prop := p x.T ∧ p x.Ti ∧ p x.p1' ∧ p x.p2' ∧ p x.q1' ∧ p x.rr ∧ p x.bh ∧ p x.Vbh ∧ p x.u ∧
  p x.Vu ∧ p x.al ∧ p x.Va

end BA

end rows

end

end ExA

end KerrPerfectFluid
