import Ring.Conv
/-! # The field equations of the five-parameter family

Coordinates `x = (t, φ, ψ, u, v)`, parameters `w m q c b`. The polynomials `X`, `at`, `ap`, `as`, `Gtt`, … are the integer polynomials
listed in `Ring/PolysA.lean`. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace Ring5
/-- The five parameters. -/
structure Par where
  (w m q c b : ℝ)
namespace Par
variable (P : Par)
/-- The arguments `u v w m q c b` of the polynomials. -/
def pt (u v : ℝ) : Fin 7 → ℝ := ![u, v, P.w, P.m, P.q, P.c, P.b]
/-- Value of a polynomial at `(u, v, w, m, q, c, b)`. -/
noncomputable def f (A : At) (u v : ℝ) : ℝ := A.d.ev 0 0 (P.pt u v)
/-- `g(z) = (z² + (w-2) z + 1) (m² z² - (1 + m² - m² w) z + 1)` -/
def g (z : ℝ) : ℝ := (z ^ 2 + (P.w - 2) * z + 1) * (P.m ^ 2 * z ^ 2 - (1 + P.m ^ 2 - P.m ^ 2 * P.w) * z + 1)
/-- Conformal factor `X / ((m-1) w² (u-v)²)`. -/
noncomputable def chi (u v : ℝ) : ℝ := P.f XA u v / ((P.m - 1) * P.w ^ 2 * (u - v) ^ 2)
/-- Components `A_t, A_φ, A_ψ` of the gauge field. -/
noncomputable def At' (u v : ℝ) : ℝ := P.f atA u v / P.f XA u v
noncomputable def Ap' (u v : ℝ) : ℝ := P.f apA u v / P.f XA u v
noncomputable def As' (u v : ℝ) : ℝ := P.f asA u v / P.f XA u v
/-- The gauge field. -/
noncomputable def gauge : Fin 5 → (Fin 5 → ℝ) → ℝ := fun i x =>
  ![P.At' (x 3) (x 4), P.Ap' (x 3) (x 4), P.As' (x 3) (x 4), 0, 0] i
/-- The metric. -/
noncomputable def metric : Mf := fun i j x =>
  let u := x 3
  let v := x 4
  let X := P.f XA u v
  let At := P.At' u v
  let Ap := P.Ap' u v
  let As := P.As' u v
  !![P.f GttA u v / X - At ^ 2, P.f GtpA u v / X - At * Ap, P.f GtsA u v / X - At * As, 0, 0;
     P.f GtpA u v / X - At * Ap, P.f GppA u v / ((u - v) ^ 2 * X) - Ap ^ 2, P.f GpsA u v / ((u - v) ^ 2 * X) - Ap * As, 0, 0;
     P.f GtsA u v / X - At * As, P.f GpsA u v / ((u - v) ^ 2 * X) - Ap * As, P.f GssA u v / ((u - v) ^ 2 * X) - As ^ 2, 0, 0;
     0, 0, 0, -(P.chi u v / P.g u), 0;
     0, 0, 0, 0, P.chi u v / P.g v] i j
/-- The part of the `(u, v)` plane on which the theorem holds. -/
def dom : Set (ℝ × ℝ) := {p | 0 < P.chi p.1 p.2 ∧ P.g p.1 ≠ 0 ∧ P.g p.2 ≠ 0}

open Sm in
theorem x_ap {Ω : Set (ℝ × ℝ)} (p : Ω) : (fun k => (![(cu : Sm Ω), cv, algebraMap ℝ _ P.w, algebraMap ℝ _ P.m, algebraMap ℝ _ P.q, algebraMap ℝ _ P.c, algebraMap ℝ _ P.b] k) p) = P.pt p.1.1 p.1.2 := by
  funext k; fin_cases k <;> rfl
open Sm in
theorem f_ap {Ω : Set (ℝ × ℝ)} (A : At) (p : Ω) : (A.d.ev 0 0 ![(cu : Sm Ω), cv, algebraMap ℝ _ P.w, algebraMap ℝ _ P.m, algebraMap ℝ _ P.q, algebraMap ℝ _ P.c, algebraMap ℝ _ P.b]) p = P.f A p.1.1 p.1.2 := by
  have h := A.d.map_ev (at' p).toRingHom 0 0 ![(cu : Sm Ω), cv, algebraMap ℝ _ P.w, algebraMap ℝ _ P.m, algebraMap ℝ _ P.q, algebraMap ℝ _ P.c, algebraMap ℝ _ P.b]
  exact h.trans (congrArg (A.d.ev 0 0) (P.x_ap p))
open Sm in
theorem e_ap {Ω : Set (ℝ × ℝ)} (e : E) (p : Ω) : (e.ev ![(cu : Sm Ω), cv, algebraMap ℝ _ P.w, algebraMap ℝ _ P.m, algebraMap ℝ _ P.q, algebraMap ℝ _ P.c, algebraMap ℝ _ P.b]) p = e.ev (P.pt p.1.1 p.1.2) := by
  have h := e.map_ev (at' p).toRingHom ![(cu : Sm Ω), cv, algebraMap ℝ _ P.w, algebraMap ℝ _ P.m, algebraMap ℝ _ P.q, algebraMap ℝ _ P.c, algebraMap ℝ _ P.b]
  exact h.trans (congrArg e.ev (P.x_ap p))
theorem es_ap (u v : ℝ) : eS.ev (P.pt u v) = u - v := rfl
theorem egu_ap (u v : ℝ) : eGu.ev (P.pt u v) = P.g u := by
  have h0 : P.pt u v 0 = u := rfl
  have h2 : P.pt u v 2 = P.w := rfl
  have h3 : P.pt u v 3 = P.m := rfl
  simp only [eGu, E.ev, h0, h2, h3, g, Int.cast_ofNat, Int.cast_one]; ring
theorem egv_ap (u v : ℝ) : eGv.ev (P.pt u v) = P.g v := by
  have h0 : P.pt u v 1 = v := rfl
  have h2 : P.pt u v 2 = P.w := rfl
  have h3 : P.pt u v 3 = P.m := rfl
  simp only [eGv, E.ev, h0, h2, h3, g, Int.cast_ofNat, Int.cast_one]; ring
theorem f_cont (A : At) : Continuous fun p : ℝ × ℝ => P.f A p.1 p.2 := by
  obtain ⟨F, hF, h⟩ := (A.d.ev 0 0 ![(Sm.cu : Sm Set.univ), Sm.cv, algebraMap ℝ _ P.w, algebraMap ℝ _ P.m, algebraMap ℝ _ P.q, algebraMap ℝ _ P.c, algebraMap ℝ _ P.b] : Sm Set.univ).2
  have e : (fun p : ℝ × ℝ => P.f A p.1 p.2) = F := by
    funext p
    have hp : p ∈ (Set.univ : Set (ℝ × ℝ)) := trivial
    rw [← h ⟨p, hp⟩]; exact (P.f_ap A ⟨p, hp⟩).symm
  rw [e]; exact continuousOn_univ.1 hF.continuousOn
theorem div_pos' (a b : ℝ) : 0 < a / b ↔ 0 < a * b := by
  rcases eq_or_ne b 0 with h | h
  · simp [h]
  · rw [show a * b = a / b * (b * b) by field_simp]
    exact (mul_pos_iff_of_pos_right (mul_self_pos.2 h)).symm
theorem dom_open : IsOpen P.dom := by
  have h : P.dom = {p : ℝ × ℝ | 0 < P.f XA p.1 p.2 * ((P.m - 1) * P.w ^ 2 * (p.1 - p.2) ^ 2)} ∩ ({p : ℝ × ℝ | P.g p.1 ≠ 0} ∩ {p : ℝ × ℝ | P.g p.2 ≠ 0}) := by
    ext p; simp only [dom, chi, div_pos', Set.mem_setOf_eq, Set.mem_inter_iff]
  rw [h]
  have c := P.f_cont XA
  refine (isOpen_lt continuous_const (by fun_prop)).inter ((isOpen_ne_fun ?_ continuous_const).inter (isOpen_ne_fun ?_ continuous_const))
  · unfold g; fun_prop
  · unfold g; fun_prop
section
variable {P}
theorem dom_X {p : ℝ × ℝ} (h : p ∈ P.dom) : P.f XA p.1 p.2 ≠ 0 := fun e => by
  have := h.1; rw [chi, e, zero_div] at this; exact lt_irrefl _ this
theorem dom_K {p : ℝ × ℝ} (h : p ∈ P.dom) : (P.m - 1) * P.w ^ 2 * (p.1 - p.2) ^ 2 ≠ 0 := fun e => by
  have := h.1; rw [chi, e, div_zero] at this; exact lt_irrefl _ this
theorem dom_s {p : ℝ × ℝ} (h : p ∈ P.dom) : p.1 - p.2 ≠ 0 := fun e => dom_K h (by rw [e]; ring)
end
/-- The solution on the domain. -/
noncomputable def un : Sm.Un P.dom_open where
  w := P.w
  m := P.m
  q := P.q
  c := P.c
  b := P.b
  hX p := by rw [P.f_ap]; exact dom_X p.2
  hs p := by rw [P.e_ap, P.es_ap]; exact dom_s p.2
  hgu p := by rw [P.e_ap, P.egu_ap]; exact p.2.2.1
  hgv p := by rw [P.e_ap, P.egv_ap]; exact p.2.2.2
theorem p_ap (A : At) (p : P.dom) : (P.un.p A 0 0) p = P.f A p.1.1 p.1.2 := P.f_ap A p
theorem s_ap (p : P.dom) : P.un.s p = p.1.1 - p.1.2 := (P.e_ap eS p).trans (P.es_ap _ _)
theorem gu_ap (p : P.dom) : P.un.gu p = P.g p.1.1 := (P.e_ap eGu p).trans (P.egu_ap _ _)
theorem gv_ap (p : P.dom) : P.un.gv p = P.g p.1.2 := (P.e_ap eGv p).trans (P.egv_ap _ _)
theorem Xi_ap (p : P.dom) : P.un.Xi p = (P.f XA p.1.1 p.1.2)⁻¹ := congrArg (·⁻¹) (P.p_ap XA p)
theorem si_ap (p : P.dom) : P.un.si p = (p.1.1 - p.1.2)⁻¹ := congrArg (·⁻¹) (P.s_ap p)
theorem gui_ap (p : P.dom) : P.un.gui p = (P.g p.1.1)⁻¹ := congrArg (·⁻¹) (P.gu_ap p)
theorem gvi_ap (p : P.dom) : P.un.gvi p = (P.g p.1.2)⁻¹ := congrArg (·⁻¹) (P.gv_ap p)
/-- constant in the conformal factor -/
noncomputable def kc : ℝ := ((P.m - 1) * P.w ^ 2)⁻¹
theorem ch_ap (p : P.dom) : P.un.sol.ch P.kc p = P.chi p.1.1 p.1.2 := by
  show P.kc * (P.un.p XA 0 0 p * (P.un.si p * P.un.si p)) = _
  rw [P.p_ap, P.si_ap, kc, chi, div_eq_mul_inv, mul_inv _ ((p.1.1 - p.1.2) ^ 2), pow_two (p.1.1 - p.1.2), mul_inv (p.1.1 - p.1.2)]; ring
theorem A0_ap (p : P.dom) : P.un.sol.A0 p = P.At' p.1.1 p.1.2 := by
  show P.un.p atA 0 0 p * P.un.Xi p = _; rw [P.p_ap, P.Xi_ap]; rfl
theorem A1_ap (p : P.dom) : P.un.sol.A1 p = P.Ap' p.1.1 p.1.2 := by
  show P.un.p apA 0 0 p * P.un.Xi p = _; rw [P.p_ap, P.Xi_ap]; rfl
theorem A2_ap (p : P.dom) : P.un.sol.A2 p = P.As' p.1.1 p.1.2 := by
  show P.un.p asA 0 0 p * P.un.Xi p = _; rw [P.p_ap, P.Xi_ap]; rfl
theorem G00_ap (p : P.dom) : P.un.sol.G00 p = P.f GttA p.1.1 p.1.2 / P.f XA p.1.1 p.1.2 := by
  show P.un.p GttA 0 0 p * P.un.Xi p = _; rw [P.p_ap, P.Xi_ap]; rfl
theorem G01_ap (p : P.dom) : P.un.sol.G01 p = P.f GtpA p.1.1 p.1.2 / P.f XA p.1.1 p.1.2 := by
  show P.un.p GtpA 0 0 p * P.un.Xi p = _; rw [P.p_ap, P.Xi_ap]; rfl
theorem G02_ap (p : P.dom) : P.un.sol.G02 p = P.f GtsA p.1.1 p.1.2 / P.f XA p.1.1 p.1.2 := by
  show P.un.p GtsA 0 0 p * P.un.Xi p = _; rw [P.p_ap, P.Xi_ap]; rfl
theorem G11_ap (p : P.dom) : P.un.sol.G11 p = P.f GppA p.1.1 p.1.2 / ((p.1.1 - p.1.2) ^ 2 * P.f XA p.1.1 p.1.2) := by
  show P.un.p GppA 0 0 p * (P.un.si p * P.un.si p * P.un.Xi p) = _; rw [P.p_ap, P.Xi_ap, P.si_ap, div_eq_mul_inv, mul_inv, pow_two, mul_inv]
theorem G12_ap (p : P.dom) : P.un.sol.G12 p = P.f GpsA p.1.1 p.1.2 / ((p.1.1 - p.1.2) ^ 2 * P.f XA p.1.1 p.1.2) := by
  show P.un.p GpsA 0 0 p * (P.un.si p * P.un.si p * P.un.Xi p) = _; rw [P.p_ap, P.Xi_ap, P.si_ap, div_eq_mul_inv, mul_inv, pow_two, mul_inv]
theorem G22_ap (p : P.dom) : P.un.sol.G22 p = P.f GssA p.1.1 p.1.2 / ((p.1.1 - p.1.2) ^ 2 * P.f XA p.1.1 p.1.2) := by
  show P.un.p GssA 0 0 p * (P.un.si p * P.un.si p * P.un.Xi p) = _; rw [P.p_ap, P.Xi_ap, P.si_ap, div_eq_mul_inv, mul_inv, pow_two, mul_inv]
theorem hh0_ap (p : P.dom) : P.un.sol.hh P.kc 0 p = -(P.chi p.1.1 p.1.2 / P.g p.1.1) := by
  show -(P.un.sol.ch P.kc p * P.un.gui p) = _; rw [P.ch_ap, P.gui_ap]; rfl
theorem hh1_ap (p : P.dom) : P.un.sol.hh P.kc 1 p = P.chi p.1.1 p.1.2 / P.g p.1.2 := by
  show P.un.sol.ch P.kc p * P.un.gvi p = _; rw [P.ch_ap, P.gvi_ap]; rfl
theorem rep_gauge (i) : Rep (P.gauge i) (P.un.sol.A5 i) := by
  intro x hx
  fin_cases i
  · exact (P.A0_ap ⟨_, hx⟩).symm
  · exact (P.A1_ap ⟨_, hx⟩).symm
  · exact (P.A2_ap ⟨_, hx⟩).symm
  · rfl
  · rfl
theorem rep_metric (i j) : Rep (P.metric i j) (P.un.sol.g5 P.kc i j) := by
  intro x hx
  have a0 := P.A0_ap ⟨_, hx⟩; have a1 := P.A1_ap ⟨_, hx⟩; have a2 := P.A2_ap ⟨_, hx⟩
  have g00 := P.G00_ap ⟨_, hx⟩; have g01 := P.G01_ap ⟨_, hx⟩; have g02 := P.G02_ap ⟨_, hx⟩
  have g11 := P.G11_ap ⟨_, hx⟩; have g12 := P.G12_ap ⟨_, hx⟩; have g22 := P.G22_ap ⟨_, hx⟩
  have q : ∀ a b : Fin 3, ∀ r : ℝ, r = P.un.sol.gm a b ⟨_, hx⟩ → r = P.un.sol.gm a b ⟨_, hx⟩ := fun _ _ _ h => h
  fin_cases i <;> fin_cases j
  · show _ = P.un.sol.G00 ⟨_, hx⟩ - P.un.sol.A0 ⟨_, hx⟩ ^ 2; rw [g00, a0]; rfl
  · show _ = P.un.sol.G01 ⟨_, hx⟩ - P.un.sol.A0 ⟨_, hx⟩ * P.un.sol.A1 ⟨_, hx⟩; rw [g01, a0, a1]; rfl
  · show _ = P.un.sol.G02 ⟨_, hx⟩ - P.un.sol.A0 ⟨_, hx⟩ * P.un.sol.A2 ⟨_, hx⟩; rw [g02, a0, a2]; rfl
  · rfl
  · rfl
  · show _ = P.un.sol.G01 ⟨_, hx⟩ - P.un.sol.A0 ⟨_, hx⟩ * P.un.sol.A1 ⟨_, hx⟩; rw [g01, a0, a1]; rfl
  · show _ = P.un.sol.G11 ⟨_, hx⟩ - P.un.sol.A1 ⟨_, hx⟩ ^ 2; rw [g11, a1]; rfl
  · show _ = P.un.sol.G12 ⟨_, hx⟩ - P.un.sol.A1 ⟨_, hx⟩ * P.un.sol.A2 ⟨_, hx⟩; rw [g12, a1, a2]; rfl
  · rfl
  · rfl
  · show _ = P.un.sol.G02 ⟨_, hx⟩ - P.un.sol.A0 ⟨_, hx⟩ * P.un.sol.A2 ⟨_, hx⟩; rw [g02, a0, a2]; rfl
  · show _ = P.un.sol.G12 ⟨_, hx⟩ - P.un.sol.A1 ⟨_, hx⟩ * P.un.sol.A2 ⟨_, hx⟩; rw [g12, a1, a2]; rfl
  · show _ = P.un.sol.G22 ⟨_, hx⟩ - P.un.sol.A2 ⟨_, hx⟩ ^ 2; rw [g22, a2]; rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact (P.hh0_ap ⟨_, hx⟩).symm
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact (P.hh1_ap ⟨_, hx⟩).symm
/-- **Main theorem.** The metric `P.metric` and the gauge field `P.gauge` satisfy the field equations of five-dimensional minimal supergravity,
`R_{ab} = (3/2) (F_{ac} F_b{}^c - (1/6) g_{ab} F²)` and `∂_a (√|g| F^{na}) = (1/4) ε^{nabcd} F_{ab} F_{cd}`, for all values of the five parameters and at all points
at which the conformal factor is positive and `g(u)`, `g(v)` are not zero. -/
theorem field_equations (x : Fin 5 → ℝ) (hc : 0 < P.chi (x 3) (x 4)) (hu : P.g (x 3) ≠ 0) (hv : P.g (x 4) ≠ 0) :
    Einstein P.metric P.gauge x ∧ Maxwell P.metric P.gauge x := by
  have hx : (x 3, x 4) ∈ P.dom := ⟨hc, hu, hv⟩
  refine P.un.sol.field_eqs (k := P.kc) ?_ (fun p => ?_) P.rep_metric P.rep_gauge x hx
  · exact inv_ne_zero fun e => dom_K hx (by rw [e, zero_mul])
  · rw [P.ch_ap]; exact p.2.1
end Par
end Ring5
