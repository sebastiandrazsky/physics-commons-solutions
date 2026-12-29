import KerrSource.Core.Setup.Fields
import KerrSource.Core.Setup.Rows
import KerrSource.Bridge.Scaled

/-! # The unknowns as formal series, their rows, formal solutions, the explicit solution -/

open Polynomial

namespace KerrPerfectFluid

namespace ExA

set_option linter.unusedVariables false

noncomputable section

variable [Spin]

/-- The unknowns, as formal series in `μ`. Interior: `χ, α, b_*, k, v`. On `S`: `X` and `rr` with `f(ζ) f(η) = (1 + e² rr)²`.
`hh`: `h(ζ) = ζ hh(ζ²)`, the harmonic part of `b, κ, u`. Laws: `L(s)/s = λ + E(s)`, `Q'(s) = λ² A + be(s)`. -/
structure St where
  (ch al bs ks vs Xs rr : Mu Fld) (hh E be : Mu ℝ[X]) (th : Mu ℝ)

/-- A real number, or a real series, as a field. -/
def cF (c : ℝ) : Mu Fld := K0 (algebraMap ℝ Fld c)
def cM (x : Mu ℝ) : Mu Fld := mc (algebraMap ℝ Fld) x
def gM (F G : Mu Fld) : Mu Fld := cF 2 * (mc Dz F * mc Dn G + mc Dn F * mc Dz G)
/-- `|∇(y a)|²/y`. -/
def GyM (a : Mu Fld) : Mu Fld := K0 yF * gM a a + cF 8 * (K0 yF * a * mc dY a) + cF 4 * a ^ 2
/-- `β₁ = 3/4 ρ - 1/4 ρ²`, `U₀ = (ρ-3)/2`, `U₁ = 9/10 ρ - 9/20 ρ² - 9/20`. -/
def be1 : Mu Fld := cF (3 / 4) * K0 rhF - cF (1 / 4) * K0 rhF ^ 2
def U0F : Mu Fld := cF (1 / 2) * K0 rhF - cF (3 / 2)
def U1F : Mu Fld := cF (9 / 10) * K0 rhF - cF (9 / 20) * K0 rhF ^ 2 - cF (9 / 20)

namespace St

variable (t : ℝ) (w : St)

/-- `hh(ζ²)`, `hh(η²)`, `F_h`, `b_h`, `κ_h`, `u_h`. -/
def hz : Mu Fld := mc (aeval (ze ^ 2)) w.hh
def hn : Mu Fld := mc (aeval (et ^ 2)) w.hh
def Fh : Mu Fld := w.hz + w.hn
def bhh : Mu Fld := mc dv (K0 et * w.hn - K0 ze * w.hz)
def kah : Mu Fld := cF (1 / 2) * (mc Dz (K0 ze * w.hz) + mc Dn (K0 et * w.hn))
def uh : Mu Fld := cF (1 / 2) * (K0 rhF * w.Fh)
/-- `s = y χ` and the laws. -/
def s : Mu Fld := K0 yF * w.ch
def L1 : Mu ℝ[X] := K0 (C (Analytic.lam t)) + w.E
def Qp : Mu ℝ[X] := K0 (C (Analytic.lam t ^ 2 * Analytic.Amp t)) + w.be
/-- `u`, `bh`, `kh` of `Scaled`, up to `u2 = U₁ + e u`. -/
def uu : Mu Fld := w.uh + w.vs
def bb : Mu Fld := be1 + w.bhh + w.bs
def kk : Mu Fld := be1 + w.kah + w.ks

def ia : IA (Mu Fld) where
  e := eps
  cs := csM
  y := K0 yF
  U0 := U0F
  U1 := U1F
  u := w.uu
  bh := w.bb
  kh := w.kk
  al := w.al
  ch := w.ch
  L1 := cpl (w.L1 t) w.s
  Lp := cpl (mc (scl fun n => n + 1) (w.L1 t)) w.s
  Q := cpl (mc (fun p => X * scl (fun n => 1 / (n + 1)) p) (w.Qp t)) w.s
  Qp := cpl (w.Qp t) w.s
  J := cpl (mc (fun p => X * scl (fun n => 1 / ((n + 1) * (n + 2))) p) (w.Qp t)) w.s
  I2 := cpl (mc (scl fun n => 1 / (n + 2)) (w.L1 t)) w.s
  th := cM w.th
  gaU0 := gM w.al U0F
  gaU1 := gM w.al U1F
  gau := gM w.al w.uu
  gab := gM w.al w.bb
  gbU0 := gM w.bb U0F
  gbU1 := gM w.bb U1F
  gbu := gM w.bb w.uu
  gcb := gM w.ch w.bb
  g00 := gM U0F U0F
  g01 := gM U0F U1F
  g0u := gM U0F w.uu
  g11 := gM U1F U1F
  g1u := gM U1F w.uu
  guu := gM w.uu w.uu
  Gya := GyM w.al
  Gyc := GyM w.ch
  yU0 := mc dY U0F
  yU1 := mc dY U1F
  yu := mc dY w.uu
  yb := mc dY w.bb
  LU0 := mc (La 3) U0F
  LU1 := mc (La 3) U1F
  Lu := mc (La 3) w.uu
  Lb := mc (La 4) w.bb
  Lk := mc (La 2) w.kk
  La := mc (La 5) w.al
  Lc := mc (La 5) w.ch

/-- `V_{b_*}`, and `h_*(ζ)/ζ` as a function on `S`. -/
def bS : Mu Fld := mc V w.bs
def hs : Mu Fld := mc hsL w.bS

/-- The entries of the rows on `S`; `T = η²`, `T⁻¹ = ζ²` there. -/
def ba : BA (Mu Fld) where
  e := eps
  cs := csM
  T := K0 (et ^ 2)
  Ti := K0 (ze ^ 2)
  p1' := cF (3 / 4) + cF (1 / 4) * K0 (et ^ 2) + w.hz + w.hs
  p2' := cF (3 / 4) + cF (1 / 4) * K0 (ze ^ 2) + w.hn + K0 (ze ^ 2) * w.hs
  q1' := cF (3 / 4) - cF (1 / 4) * K0 (et ^ 2) + mc Dz (K0 ze * w.hz) + (1 - K0 (et ^ 2)) * w.bS
  q2' := cF (3 / 4) - cF (1 / 4) * K0 (ze ^ 2) + mc Dn (K0 et * w.hn) + (1 - K0 (ze ^ 2)) * w.bS
  rr := w.rr
  bh := w.bhh
  Vbh := mc V w.bhh + w.bS
  u := w.uu
  Vu := mc V w.uu
  ka := w.kah + w.ks
  al := w.al
  Va := mc V w.al
  Xx := w.Xs
  th := cM w.th

/-- Symmetry, and the Dirichlet conditions of `χ` and `b_*`, up to order `n`. -/
structure Adm (n : ℕ) : Prop where
  sym : ∀ k < n, Sym (PowerSeries.coeff k w.ch) ∧ Sym (PowerSeries.coeff k w.al) ∧ Sym (PowerSeries.coeff k w.bs) ∧
    Sym (PowerSeries.coeff k w.ks) ∧ Sym (PowerSeries.coeff k w.vs) ∧ Sym (PowerSeries.coeff k w.Xs) ∧ Sym (PowerSeries.coeff k w.rr)
  chS : ∀ k < n, VS (PowerSeries.coeff k w.ch)
  bsS : ∀ k < n, VS (PowerSeries.coeff k w.bs)

/-- **All equations hold up to order `n` in `μ`.** -/
structure Sol (n : ℕ) : Prop extends w.Adm n where
  int : ∀ K, n ≤ K → ∀ k < n, ∀ i, PowerSeries.coeff k ((w.ia t).rows K i) = 0
  bdy : ∀ K, n ≤ K → ∀ k < n, ∀ i, VS (PowerSeries.coeff k (w.ba.rows K epr i))
  bch : ∀ k < n, VS (PowerSeries.coeff k (mc V w.ch - cF (1 / 2) * mu * w.Xs))

end St

/-- The explicit solution for `μ = 0` (Theorem 5.2 of the written proof). -/
structure Base (t : ℝ) where
  (ch al v : Fld) (h1 h3 th X0 : ℝ)
  X0_pos : 0 < X0
  sym : Sym ch ∧ Sym al ∧ Sym v
  ch_rad : ∀ a b, a ≠ b → cf ch.1 a b = 0
  ch_val : ∀ ρ, ∑' a, cf ch.1 a a * ρ ^ a = Analytic.Amp t * Analytic.G t ρ
  chS : VS ch ∧ VS (V ch)

/-- The state that belongs to it. `b_* = k = 0`, `L = λ s`, `Q = λ² A s`. -/
def Base.st {t : ℝ} (b : Base t) : St where
  ch := K0 b.ch
  al := K0 b.al
  bs := 0
  ks := 0
  vs := K0 b.v
  Xs := cF b.X0
  rr := cF (1 - Spin.j ^ 2 / 4) + cF (Spin.j ^ 2 / 8) * (K0 (et ^ 2) + K0 (ze ^ 2)) + cF (b.h1) + cF (b.h3 / 2) * (K0 (et ^ 2) + K0 (ze ^ 2))
  hh := K0 (C b.h1 + C b.h3 * X)
  E := 0
  be := 0
  th := K0 b.th

/-- It solves the leading parts of all rows. -/
structure Base.Lead {t : ℝ} (b : Base t) : Prop where
  int : ∀ i, (b.st.ia t).lead (K0 rhF) i = 0
  bdy : ∀ i, VS (PowerSeries.coeff 0 (b.st.ba.lead i))

/-- A state with leading term `b`. -/
def St.Over {t : ℝ} (w : St) (b : Base t) : Prop :=
  PowerSeries.coeff 0 w.ch = b.ch ∧ PowerSeries.coeff 0 w.al = b.al ∧ PowerSeries.coeff 0 w.bs = 0 ∧ PowerSeries.coeff 0 w.ks = 0 ∧
  PowerSeries.coeff 0 w.vs = b.v ∧ PowerSeries.coeff 0 w.Xs = algebraMap ℝ Fld b.X0 ∧
  PowerSeries.coeff 0 w.rr = PowerSeries.coeff 0 b.st.rr ∧
  PowerSeries.coeff 0 w.hh = C b.h1 + C b.h3 * X ∧ PowerSeries.coeff 0 w.E = 0 ∧ PowerSeries.coeff 0 w.be = 0 ∧
  PowerSeries.coeff 0 w.th = b.th

end

end ExA

end KerrPerfectFluid
