import Ring.Exterior
import Ring.Tr
import Ring.Sig
import Ring.Scale
/-! # Lorentzian signature on the exterior, and the final theorem -/
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000
namespace Ring5
namespace Par
/-- The straight path from `q = c = b = 0` to the given parameters. -/
def path (P : Par) (t : ℝ) : Par := ⟨P.w, P.m, t * P.q, t * P.c, t * P.b⟩
theorem path_one (P : Par) : P.path 1 = P := by simp [path]
theorem path_cont (P : Par) (A : At) (u v : ℝ) : Continuous fun t => (P.path t).f A u v := by
  let y : Fin 7 → C(ℝ, ℝ) := ![ContinuousMap.const ℝ u, ContinuousMap.const ℝ v, ContinuousMap.const ℝ P.w, ContinuousMap.const ℝ P.m,
    ⟨fun t => t * P.q, by fun_prop⟩, ⟨fun t => t * P.c, by fun_prop⟩, ⟨fun t => t * P.b, by fun_prop⟩]
  have h : (fun t => (P.path t).f A u v) = (A.d.ev 0 0 y : C(ℝ, ℝ)) := by
    funext t
    have h := A.d.map_ev ((Pi.evalRingHom (fun _ : ℝ => ℝ) t).comp (ContinuousMap.coeFnRingHom : C(ℝ, ℝ) →+* (ℝ → ℝ))) 0 0 y
    refine Eq.trans ?_ h.symm
    refine congrArg (A.d.ev 0 0) ?_
    funext i; fin_cases i <;> rfl
  rw [h]; exact (A.d.ev 0 0 y).continuous
/-- The block of the metric in the directions `t, φ, ψ`. -/
noncomputable def mb (P : Par) (u v : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![P.f GttA u v / P.f XA u v - P.At' u v ^ 2, P.f GtpA u v / P.f XA u v - P.At' u v * P.Ap' u v, P.f GtsA u v / P.f XA u v - P.At' u v * P.As' u v;
     P.f GtpA u v / P.f XA u v - P.At' u v * P.Ap' u v, P.f GppA u v / ((u - v) ^ 2 * P.f XA u v) - P.Ap' u v ^ 2, P.f GpsA u v / ((u - v) ^ 2 * P.f XA u v) - P.Ap' u v * P.As' u v;
     P.f GtsA u v / P.f XA u v - P.At' u v * P.As' u v, P.f GpsA u v / ((u - v) ^ 2 * P.f XA u v) - P.Ap' u v * P.As' u v, P.f GssA u v / ((u - v) ^ 2 * P.f XA u v) - P.As' u v ^ 2]
theorem mb_herm (P : Par) (u v : ℝ) : (P.mb u v).IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl
/-- The determinant of the block is `g(u) g(v) / (u-v)⁴`. -/
theorem mb_det (P : Par) {u v : ℝ} (h : (u, v) ∈ P.dom) : (P.mb u v).det * (u - v) ^ 4 = P.g u * P.g v := by
  have hd : P.un.sol.gm.det * P.un.sol.Km.det = 1 := by rw [← Matrix.det_mul, P.un.sol.gK, Matrix.det_one]
  rw [P.un.sol.detK] at hd
  have h1 := congrArg (fun f : Sm P.dom => f ⟨(u, v), h⟩) hd
  have e : P.un.sol.gm.det ⟨(u, v), h⟩ = (P.mb u v).det := by
    have a0 := P.A0_ap ⟨_, h⟩; have a1 := P.A1_ap ⟨_, h⟩; have a2 := P.A2_ap ⟨_, h⟩
    have g00 := P.G00_ap ⟨_, h⟩; have g01 := P.G01_ap ⟨_, h⟩; have g02 := P.G02_ap ⟨_, h⟩
    have g11 := P.G11_ap ⟨_, h⟩; have g12 := P.G12_ap ⟨_, h⟩; have g22 := P.G22_ap ⟨_, h⟩
    have q : (Matrix.of fun a b => P.un.sol.gm a b ⟨(u, v), h⟩) = P.mb u v := by
      ext a b
      fin_cases a <;> fin_cases b
      · show P.un.sol.G00 ⟨_, h⟩ - P.un.sol.A0 ⟨_, h⟩ ^ 2 = _; rw [g00, a0]; rfl
      · show P.un.sol.G01 ⟨_, h⟩ - P.un.sol.A0 ⟨_, h⟩ * P.un.sol.A1 ⟨_, h⟩ = _; rw [g01, a0, a1]; rfl
      · show P.un.sol.G02 ⟨_, h⟩ - P.un.sol.A0 ⟨_, h⟩ * P.un.sol.A2 ⟨_, h⟩ = _; rw [g02, a0, a2]; rfl
      · show P.un.sol.G01 ⟨_, h⟩ - P.un.sol.A0 ⟨_, h⟩ * P.un.sol.A1 ⟨_, h⟩ = _; rw [g01, a0, a1]; rfl
      · show P.un.sol.G11 ⟨_, h⟩ - P.un.sol.A1 ⟨_, h⟩ ^ 2 = _; rw [g11, a1]; rfl
      · show P.un.sol.G12 ⟨_, h⟩ - P.un.sol.A1 ⟨_, h⟩ * P.un.sol.A2 ⟨_, h⟩ = _; rw [g12, a1, a2]; rfl
      · show P.un.sol.G02 ⟨_, h⟩ - P.un.sol.A0 ⟨_, h⟩ * P.un.sol.A2 ⟨_, h⟩ = _; rw [g02, a0, a2]; rfl
      · show P.un.sol.G12 ⟨_, h⟩ - P.un.sol.A1 ⟨_, h⟩ * P.un.sol.A2 ⟨_, h⟩ = _; rw [g12, a1, a2]; rfl
      · show P.un.sol.G22 ⟨_, h⟩ - P.un.sol.A2 ⟨_, h⟩ ^ 2 = _; rw [g22, a2]; rfl
    rw [← q, Matrix.det_fin_three, Matrix.det_fin_three]; rfl
  have h2 : P.un.sol.gm.det ⟨(u, v), h⟩ * (P.un.s ⟨(u, v), h⟩ ^ 4 * (P.un.gui ⟨(u, v), h⟩ * P.un.gvi ⟨(u, v), h⟩)) = 1 := h1
  rw [e, P.s_ap, P.gui_ap, P.gvi_ap] at h2
  have n1 : P.g u ≠ 0 := h.2.1
  have n2 : P.g v ≠ 0 := h.2.2
  field_simp at h2
  linear_combination h2
end Par
theorem RingPar.path {P : Par} (H : RingPar P) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : RingPar (P.path t) := by
  obtain ⟨hw, hm, hmw, hb, hc, hF1, hF2⟩ := H
  obtain ⟨t0, t1⟩ := ht
  have at1 : |t| ≤ 1 := by rw [abs_of_nonneg t0]; exact t1
  have hE : 0 ≤ (1 - P.m) ^ 2 - P.m ^ 2 * P.w := by
    have h1 : 0 ≤ 1 - |P.m| := by linarith
    have := hmw.trans (pow_le_pow_left₀ h1 (by linarith [le_abs_self P.m] : 1 - |P.m| ≤ 1 - P.m) 2)
    linarith
  have hK : 0 ≤ P.q ^ 2 * (P.w - 4) * ((1 - P.m) ^ 2 - P.m ^ 2 * P.w) := mul_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) hE
  have hp : 0 ≤ t * (1 - t) * (P.q ^ 2 * (P.w - 4) * ((1 - P.m) ^ 2 - P.m ^ 2 * P.w)) := mul_nonneg (mul_nonneg t0 (by linarith)) hK
  have key : ∀ F l : ℝ, F = 1 - P.q ^ 2 * (P.w - 4) * ((1 - P.m) ^ 2 - P.m ^ 2 * P.w) + l → 0 < F →
      0 < 1 - (t * P.q) ^ 2 * (P.w - 4) * ((1 - P.m) ^ 2 - P.m ^ 2 * P.w) + t * l := by
    intro F l hF hF0
    have e : 1 - (t * P.q) ^ 2 * (P.w - 4) * ((1 - P.m) ^ 2 - P.m ^ 2 * P.w) + t * l =
        (1 - t) + t * F + t * (1 - t) * (P.q ^ 2 * (P.w - 4) * ((1 - P.m) ^ 2 - P.m ^ 2 * P.w)) := by rw [hF]; ring
    rw [e]
    rcases t1.eq_or_lt with h | h
    · rw [h] at hp ⊢; linarith
    · have := mul_nonneg t0 hF0.le; linarith
  refine ⟨hw, hm, hmw, ?_, ?_, ?_, ?_⟩
  · show |t * P.b| < 1
    rw [abs_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) at1) hb
  · show |t * P.c| < 1
    rw [abs_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) at1) hc
  · have := key _ (P.q * (1 - P.m) * (P.w - 4)) rfl hF1
    show 0 < 1 - (t * P.q) ^ 2 * (P.w - 4) * ((1 - P.m) ^ 2 - P.m ^ 2 * P.w) + t * P.q * (1 - P.m) * (P.w - 4)
    linarith
  · have := key _ (-(P.q * (1 - P.m) * (P.w - 4))) (by ring) hF2
    show 0 < 1 - (t * P.q) ^ 2 * (P.w - 4) * ((1 - P.m) ^ 2 - P.m ^ 2 * P.w) - t * P.q * (1 - P.m) * (P.w - 4)
    linarith
theorem Ext.path {P : Par} {u v : ℝ} (U : Ext P u v) (t : ℝ) : Ext (P.path t) u v := ⟨U.hu, U.hv, U.hv1, U.hv2, U.hv3⟩
theorem mb_neg {P : Par} (H : RingPar P) {u v : ℝ} (U : Ext P u v) : (P.mb u v).det < 0 := by
  obtain ⟨h1, h2, h3⟩ := ext_dom H U
  have hD : (u, v) ∈ P.dom := ⟨h1, h2.ne, h3.ne'⟩
  have h := P.mb_det hD
  have hs : u - v ≠ 0 := Par.dom_s hD
  have h4 : 0 < (u - v) ^ 4 := by positivity
  have h5 : (P.mb u v).det * (u - v) ^ 4 < 0 := by rw [h]; exact mul_neg_of_neg_of_pos h2 h3
  by_contra hc
  exact absurd (mul_nonneg (not_lt.1 hc) h4.le) (not_le.2 h5)
theorem mb_nsd {P : Par} (H : RingPar P) {u v : ℝ} (U : Ext P u v) : ¬ Nsd (P.mb u v) := by
  have hD : ∀ t ∈ Set.Icc (0 : ℝ) 1, (u, v) ∈ (P.path t).dom := fun t ht => by
    obtain ⟨h1, h2, h3⟩ := ext_dom (H.path ht) (U.path t); exact ⟨h1, h2.ne, h3.ne'⟩
  have hX : ∀ t ∈ Set.Icc (0 : ℝ) 1, (P.path t).f XA u v ≠ 0 := fun t ht => Par.dom_X (hD t ht)
  have hs : u - v ≠ 0 := Par.dom_s (hD 0 (by constructor <;> norm_num))
  have cf : ∀ A, ContinuousOn (fun t => (P.path t).f A u v) (Set.Icc 0 1) := fun A => (P.path_cont A u v).continuousOn
  have c1 : ∀ A, ContinuousOn (fun t => (P.path t).f A u v / (P.path t).f XA u v) (Set.Icc 0 1) := fun A => (cf A).div (cf XA) hX
  have c2 : ∀ A, ContinuousOn (fun t => (P.path t).f A u v / ((u - v) ^ 2 * (P.path t).f XA u v)) (Set.Icc 0 1) := fun A =>
    (cf A).div (continuousOn_const.mul (cf XA)) fun t ht => mul_ne_zero (pow_ne_zero 2 hs) (hX t ht)
  have h := nsd_path (fun t => (P.path t).mb u v) (fun t => (P.path t).mb_herm u v) ?_ (fun t ht => mb_neg (H.path ht) (U.path t)) ?_
  · have e : (P.path 1).mb u v = P.mb u v := by rw [P.path_one]
    simp only [e] at h; exact h
  · intro i j
    fin_cases i <;> fin_cases j
    · exact (c1 GttA).sub ((c1 atA).pow 2)
    · exact (c1 GtpA).sub ((c1 atA).mul (c1 apA))
    · exact (c1 GtsA).sub ((c1 atA).mul (c1 asA))
    · exact (c1 GtpA).sub ((c1 atA).mul (c1 apA))
    · exact (c2 GppA).sub ((c1 apA).pow 2)
    · exact (c2 GpsA).sub ((c1 apA).mul (c1 asA))
    · exact (c1 GtsA).sub ((c1 atA).mul (c1 asA))
    · exact (c2 GpsA).sub ((c1 apA).mul (c1 asA))
    · exact (c2 GssA).sub ((c1 asA).pow 2)
  · have m0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> norm_num
    have hb := base ((P.path 0).pt u v) (zero_mul P.q) (zero_mul P.c) (zero_mul P.b)
    have hb' : (P.path 0).f GssA u v * (P.path 0).f XA u v - (u - v) ^ 2 * (P.path 0).f asA u v ^ 2 = -(P.path 0).g u * (P.path 0).f XA u v ^ 2 := hb
    have hX0 := hX 0 m0
    have hg : (P.path 0).g u < 0 := (ext_dom (H.path m0) (U.path 0)).2.1
    have e : (P.path 0).mb u v 2 2 = -(P.path 0).g u / (u - v) ^ 2 := by
      show (P.path 0).f GssA u v / ((u - v) ^ 2 * (P.path 0).f XA u v) - ((P.path 0).f asA u v / (P.path 0).f XA u v) ^ 2 = _
      field_simp
      linear_combination hb'
    show 0 < (P.path 0).mb u v 2 2
    rw [e]; exact div_pos (by linarith) (by positivity)
/-- The metric has Lorentzian signature on the exterior. -/
theorem lorentzian {P : Par} (H : RingPar P) (x : Fin 5 → ℝ) (U : Ext P (x 3) (x 4)) : Lorentzian fun i j => P.metric i j x := by
  obtain ⟨h1, h2, h3⟩ := ext_dom H U
  refine sig5 _ (P.mb (x 3) (x 4)) (-(P.chi (x 3) (x 4) / P.g (x 3))) (P.chi (x 3) (x 4) / P.g (x 4)) (neg_pos.2 (div_neg_of_pos_of_neg h1 h2)) (div_pos h1 h3) ?_
    (P.mb_herm _ _) (mb_neg H U) (mb_nsd H U)
  funext i j
  fin_cases i <;> fin_cases j <;> rfl
/-- **The black rings solve the field equations.** Coordinates `x = (t, φ, ψ, u, v)`. For every value of the five parameters `w m q c b` in the domain
`RingPar` and every point of the exterior region `Ext`, the explicit metric `P.metric` has Lorentzian signature, and `P.metric`, `P.gauge` satisfy the
Einstein and Maxwell equations of five-dimensional minimal supergravity. -/
theorem black_ring_solution (P : Par) (H : RingPar P) (x : Fin 5 → ℝ) (U : Ext P (x 3) (x 4)) :
    Lorentzian (fun i j => P.metric i j x) ∧ Einstein P.metric P.gauge x ∧ Maxwell P.metric P.gauge x := by
  obtain ⟨e, m, _⟩ := black_ring P H x U
  exact ⟨lorentzian H x U, e, m⟩
/-- The components of the metric and of the gauge field are smooth at every point of the exterior. (The derivatives in the field equations are
therefore derivatives in the usual sense.) -/
theorem smooth_of_rep {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {f : (Fin 5 → ℝ) → ℝ} {F : Sm Ω} (h : Rep f F) {x : Fin 5 → ℝ} (hx : (x 3, x 4) ∈ Ω) :
    ContDiffAt ℝ (⊤ : ℕ∞) f x := by
  obtain ⟨φ, hφ, he⟩ := F.2
  have hc : Continuous fun y : Fin 5 → ℝ => (y 3, y 4) := by fun_prop
  have h1 : ContDiffAt ℝ (⊤ : ℕ∞) φ (x 3, x 4) := (hφ.contDiffAt (hΩ.mem_nhds hx)).of_le (by exact_mod_cast le_rfl)
  have h2 : ContDiffAt ℝ (⊤ : ℕ∞) (fun y : Fin 5 → ℝ => φ (y 3, y 4)) x :=
    ContDiffAt.comp x h1 (by fun_prop : ContDiffAt ℝ (⊤ : ℕ∞) (fun y : Fin 5 → ℝ => (y 3, y 4)) x)
  refine h2.congr_of_eventuallyEq ?_
  filter_upwards [(hΩ.preimage hc).mem_nhds hx] with y hy
  exact (h y hy).trans (he ⟨_, hy⟩)
theorem smooth {P : Par} (H : RingPar P) (x : Fin 5 → ℝ) (U : Ext P (x 3) (x 4)) :
    (∀ i j, ContDiffAt ℝ (⊤ : ℕ∞) (P.metric i j) x) ∧ ∀ i, ContDiffAt ℝ (⊤ : ℕ∞) (P.gauge i) x := by
  obtain ⟨h1, h2, h3⟩ := ext_dom H U
  have hD : (x 3, x 4) ∈ P.dom := ⟨h1, h2.ne, h3.ne'⟩
  exact ⟨fun i j => smooth_of_rep P.dom_open (P.rep_metric i j) hD, fun i => smooth_of_rep P.dom_open (P.rep_gauge i) hD⟩
/-- The value of `c` for which the rings have no conical singularity. -/
noncomputable def balC (m b : ℝ) : ℝ := -b * (3 * m - b ^ 2) / (1 - 3 * m * b ^ 2)
theorem balC_lt {m b : ℝ} (h1 : -1 < m) (h3 : m < 1 / 3) (hb : |b| < 1) : |balC m b| < 1 := by
  have hb2 : b ^ 2 < 1 := by have := sq_lt_sq' (abs_lt.1 hb).1 (abs_lt.1 hb).2; linarith
  have hd : 0 < 1 - 3 * m * b ^ 2 := by have := mul_nonneg (sq_nonneg b) (by linarith : 0 ≤ 1 - 3 * m); linarith
  rw [balC, abs_div, abs_of_pos hd, div_lt_one hd]
  refine abs_lt_of_sq_lt_sq ?_ hd.le
  have h : 0 < (1 - b ^ 2) * ((1 - b ^ 2) ^ 2 + 3 * b ^ 2 * ((1 - 3 * m) * (1 + m))) := by
    have h4 : 0 < 1 - b ^ 2 := by linarith
    have h5 : 0 < (1 - 3 * m) * (1 + m) := mul_pos (by linarith) (by linarith)
    positivity
  linarith
/-- **The five-parameter family.** Parameters: a length `L > 0` and `w, m, q, b`; the parameter `c` has the balanced value `balC m b`. On the exterior region the
metric `L² g` is Lorentzian, metric and gauge field are smooth, and they satisfy the field equations of five-dimensional minimal supergravity. -/
theorem five_parameter_family {L w m q b : ℝ} (hL : 0 < L) (hw : 4 < w) (hm : |m| < 1) (hmw : m ^ 2 * w ≤ (1 - |m|) ^ 2) (hb : |b| < 1)
    (hF1 : 0 < 1 - q ^ 2 * (w - 4) * ((1 - m) ^ 2 - m ^ 2 * w) + q * (1 - m) * (w - 4))
    (hF2 : 0 < 1 - q ^ 2 * (w - 4) * ((1 - m) ^ 2 - m ^ 2 * w) - q * (1 - m) * (w - 4))
    (x : Fin 5 → ℝ) (U : Ext ⟨w, m, q, balC m b, b⟩ (x 3) (x 4)) :
    let P : Par := ⟨w, m, q, balC m b, b⟩
    Lorentzian (fun i j => scM L P.metric i j x) ∧
    (∀ i j, ContDiffAt ℝ (⊤ : ℕ∞) (scM L P.metric i j) x) ∧ (∀ i, ContDiffAt ℝ (⊤ : ℕ∞) (scA L P.gauge i) x) ∧
    Einstein (scM L P.metric) (scA L P.gauge) x ∧ Maxwell (scM L P.metric) (scA L P.gauge) x := by
  intro P
  have hm3 : |m| < 1 / 3 := by
    by_contra h
    have h := not_lt.1 h
    have h1 : |m| ^ 2 = m ^ 2 := sq_abs m
    have h2 : 0 < m ^ 2 := by rw [← h1]; have : 0 < |m| := by linarith
                              positivity
    have h3 := mul_lt_mul_of_pos_left hw h2
    have h4 : (1 - |m|) ^ 2 ≤ (2 * |m|) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    rw [mul_pow, h1] at h4; linarith
  have H : RingPar P := ⟨hw, hm, hmw, hb, balC_lt (abs_lt.1 hm).1 (abs_lt.1 hm3).2 hb, hF1, hF2⟩
  obtain ⟨⟨e, n, he⟩, hE, hMx⟩ := black_ring_solution P H x U
  obtain ⟨s1, s2⟩ := smooth H x U
  refine ⟨⟨fun a i => L⁻¹ * e a i, n, fun a b => ?_⟩, fun i j => contDiffAt_const.mul (s1 i j), fun i => contDiffAt_const.mul (s2 i),
    sc_einstein _ _ hL hE, sc_maxwell _ _ hL hMx⟩
  rw [← he a b]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  show L⁻¹ * e a i * (L ^ 2 * P.metric i j x) * (L⁻¹ * e b j) = _
  have := hL.ne'
  field_simp
/-- The non-extremal part of the parameter domain, as a set of points `(w, m, q, c, b)`. -/
def openPar : Set (Fin 5 → ℝ) := {y | 4 < y 0 ∧ |y 1| < 1 ∧ y 1 ^ 2 * y 0 < (1 - |y 1|) ^ 2 ∧ |y 4| < 1 ∧ |y 3| < 1 ∧
  0 < 1 - y 2 ^ 2 * (y 0 - 4) * ((1 - y 1) ^ 2 - y 1 ^ 2 * y 0) + y 2 * (1 - y 1) * (y 0 - 4) ∧
  0 < 1 - y 2 ^ 2 * (y 0 - 4) * ((1 - y 1) ^ 2 - y 1 ^ 2 * y 0) - y 2 * (1 - y 1) * (y 0 - 4)}
theorem openPar_isOpen : IsOpen openPar := by
  unfold openPar
  simp only [Set.ofPred_and]
  refine IsOpen.inter ?_ (IsOpen.inter ?_ (IsOpen.inter ?_ (IsOpen.inter ?_ (IsOpen.inter ?_ (IsOpen.inter ?_ ?_))))) <;>
    exact isOpen_lt (by fun_prop) (by fun_prop)
theorem openPar_ring {y : Fin 5 → ℝ} (h : y ∈ openPar) : RingPar ⟨y 0, y 1, y 2, y 3, y 4⟩ := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact ⟨h1, h2, h3.le, h4, h5, h6, h7⟩
/-- The domain is not empty: `w = 5`, `m = q = c = b = 1/10`, `u = -1`, `v = 0`. -/
theorem nonempty : RingPar ⟨5, 1 / 10, 1 / 10, 1 / 10, 1 / 10⟩ ∧ Ext ⟨5, 1 / 10, 1 / 10, 1 / 10, 1 / 10⟩ (-1) 0 := by
  have a : |(1 / 10 : ℝ)| = 1 / 10 := abs_of_pos (by norm_num)
  constructor
  · constructor <;> simp only [a] <;> norm_num
  · constructor <;> norm_num
end Ring5
#print axioms Ring5.Par.field_equations
#print axioms Ring5.black_ring_solution
#print axioms Ring5.five_parameter_family
#print axioms Ring5.nonempty
#print axioms Ring5.openPar_isOpen
#print axioms Ring5.openPar_ring
