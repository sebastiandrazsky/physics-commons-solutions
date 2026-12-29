import KerrSource.Core.Estimate.Identities

/-! # The formal solution: the linear operator of one order -/

open Polynomial

namespace KerrPerfectFluid

variable [Spin]

namespace ExA

noncomputable section

/-- A change of one order in `μ`. -/
structure Dt where
  (ch al bs ks vs Xs rr : Fld) (hh E be : ℝ[X]) (th : ℝ)

def Dt.st (d : Dt) : St := ⟨K0 d.ch, K0 d.al, K0 d.bs, K0 d.ks, K0 d.vs, K0 d.Xs, K0 d.rr, K0 d.hh, K0 d.E, K0 d.be, K0 d.th⟩
/-- `w + μ^k d`. -/
def St.pert (w : St) (k : ℕ) (d : Dt) : St where
  ch := w.ch + mu ^ k * K0 d.ch
  al := w.al + mu ^ k * K0 d.al
  bs := w.bs + mu ^ k * K0 d.bs
  ks := w.ks + mu ^ k * K0 d.ks
  vs := w.vs + mu ^ k * K0 d.vs
  Xs := w.Xs + mu ^ k * K0 d.Xs
  rr := w.rr + mu ^ k * K0 d.rr
  hh := w.hh + mu ^ k * K0 d.hh
  E := w.E + mu ^ k * K0 d.E
  be := w.be + mu ^ k * K0 d.be
  th := w.th + mu ^ k * K0 d.th

structure Dt.Adm (d : Dt) : Prop where
  sym : Sym d.ch ∧ Sym d.al ∧ Sym d.bs ∧ Sym d.ks ∧ Sym d.vs ∧ Sym d.Xs ∧ Sym d.rr
  chS : VS d.ch
  bsS : VS d.bs

/-- Order zero of a field that is built from `d` alone. -/
def z0 (F : Mu Fld) : Fld := PowerSeries.coeff 0 F
/-- The linear operator `𝖯_{Ξ₀}` of one order, interior rows. -/
def linI {t : ℝ} (b : Base t) (d : Dt) : Fin 5 → Fld :=
  let s0 : Fld := yF * b.ch
  let l := Analytic.lam t
  ![La 5 d.ch + (l ^ 2) • d.ch + l • (b.ch * aeval s0 (scl (fun n => n + 2) d.E)) - aeval s0 d.be,
    La 5 d.al - (12 * l) • d.ch - (12:ℝ) • (b.ch * aeval s0 d.E),
    La 4 d.bs, (2:ℝ) • La 2 d.ks,
    La 3 d.vs - (6:ℝ) • d.ks + ra d.bs - (12:ℝ) • aeval s0 (X * scl (fun n => 1 / (n + 1)) d.be)
      - (12 * l ^ 2 * Analytic.Amp t) • (yF * d.ch)]
/-- The rows on `S`. The rows 0 to 5 are affine; `Dt.zero` removes the constants. -/
def Dt.zero : Dt := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
/-- `y` on `S`, as it occurs in the rows: `(2 - T - T⁻¹)/4`. It differs from `yF` by a multiple of `1 - ρ`. -/
def yS : Fld := (1 / 4 : ℝ) • (2 - et ^ 2 - ze ^ 2)
def linB {t : ℝ} (b : Base t) (d : Dt) (i : Fin 7) : Fld :=
  if i.1 < 6 then z0 (d.st.ba.lead i) - z0 (Dt.zero.st.ba.lead i)
  else z0 (cF (5 / 4) * (cM (K0 d.th) - d.st.uu)) - (2 * b.X0) • (yS * d.Xs)

/-- Symmetric under `T → 1/T` on `S`, without odd powers. -/
def SyS (φ : Fld) : Prop := (∀ d, rS φ.1 d = rS φ.1 (-d)) ∧ ∀ d, Odd d → rS φ.1 d = 0
/-- `φ`, `ψ` are the values on `S` of `Φ` and `V_Φ` for a symmetric function `Φ`: `ψ - ψ* = -2T∂_T φ`. -/
def Pair (φ ψ : Fld) : Prop := SyS φ ∧ (∀ d, rS ψ.1 d - rS ψ.1 (-d) = -d * rS φ.1 d) ∧ ∀ d, Odd d → rS ψ.1 d = 0

end

end ExA

end KerrPerfectFluid
