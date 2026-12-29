import KerrSource.Existence
import KerrSource.Bridge.PressureLowerBound

/-! # A family of perfect-fluid sources of the Kerr metrics of small mass with `a = j M`, `j > 0` fixed

`KerrPerfectFluid.kerrSource_family`: for every mass `M` below some `M0 > 0` there is a source in the sense of the registered
definition with mass `M` and spin parameter `j M`, the law `p = ρ - ρ_s` with the constant `ρ_s = (3M/4π)(1 - 16M/5)`,
strictly positive pressure in the interior, and a velocity with a non-zero meridional component. -/

open scoped BigOperators Matrix ContDiff NNReal Matrix.Norms.Elementwise

namespace KerrPerfectFluid

variable [Spin]

noncomputable section

/-- The bound for the regular form of the pressure, axis included. -/
theorem Data.tp_lower {d : Data} {δ c : ℝ} (h : d.IsSol δ)
    (hc : ∀ p : Pt, 0 < p.1 → p.1 + p.2 ^ 2 < 1 → c * (1 - p.1 - p.2 ^ 2) ≤ d.twoP p) {p : Pt} (hp : 0 ≤ p.1)
    (h1 : p.1 + p.2 ^ 2 < 1) : c * (1 - p.1 - p.2 ^ 2) ≤ d.tp p := by
  have c1 : Continuous fun t : ℝ => d.tp (p.1 + t, p.2) := (JetsA_smtp h).continuous.comp (by fun_prop)
  have c2 : Continuous fun t : ℝ => c * (1 - (p.1 + t) - p.2 ^ 2) := by fun_prop
  have t1 := (c1.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have t2 := (c2.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have e : ∀ᶠ t in nhdsWithin (0:ℝ) (Set.Ioi 0), c * (1 - (p.1 + t) - p.2 ^ 2) ≤ d.tp (p.1 + t, p.2) := by
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 - p.1 - p.2 ^ 2 by linarith)] with t ht
    have h2 : 0 < p.1 + t := by linarith [ht.1]
    rw [← tp_eq h (by exact h2)]
    exact hc (p.1 + t, p.2) h2 (by show p.1 + t + p.2 ^ 2 < 1; linarith [ht.2])
  have := le_of_tendsto_of_tendsto t2 t1 e
  simpa using this

/-- `geometry_main'` with the source that it builds. -/
theorem Data.good_of_small {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    ∃ ε > 0, ∀ d : Data, d.IsSol δ → d.Small δ ε →
      ∃ (e : Space ≃ₜ Space) (κ : ℝ), κ ≤ 1 / 100 ∧ d.Good δ e κ ∧ (d.src δ e).IsKerrSource := by
  obtain ⟨κ, hκ, hκ1, nm⟩ := Data.near_mink
  obtain ⟨ε1, he1, H1⟩ := Data.gpre_near hδ hκ
  obtain ⟨ε2, he2, H2⟩ := Data.chart_near hδ hδ1 hκ
  refine ⟨min (1 / 100) (min ε1 ε2), by positivity, fun d hd hs => ?_⟩
  have mono : ∀ {a b : ℝ}, a ≤ b → d.Small δ a → d.Small δ b := fun {a b} hab h =>
    { M_le := h.M_le.trans hab
      a_le := h.a_le.trans hab
      fields := fun p h0 h1 => by
        obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h.fields p h0 h1
        exact ⟨a1.trans hab, a2.trans hab, a3.trans hab, a4.trans hab, a5.trans hab, a6.trans hab⟩
      laws := fun p h0 h1 => by
        obtain ⟨a1, a2⟩ := h.laws p h0 h1
        exact ⟨a1.trans (mul_le_mul_of_nonneg_right hab h0), a2.trans (mul_le_mul_of_nonneg_right hab (by positivity))⟩
      collar := fun p h0 h1 => by
        obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h.collar p h0 h1
        exact ⟨a1.trans hab, a2.trans hab, a3.trans hab, a4.trans hab, a5.trans hab, a6.trans hab⟩ }
  have hs0 := mono (min_le_left _ _) hs
  have hs1 := mono ((min_le_right _ _).trans (min_le_left _ _)) hs
  have hs2 := mono ((min_le_right _ _).trans (min_le_right _ _)) hs
  have hn := H2 d hd hs2
  have hκ1' : (⟨κ, hκ.le⟩ : ℝ≥0) < 1 :=
    NNReal.coe_lt_coe.mp (show κ < 1 by linarith)
  obtain ⟨e, he, hsm⟩ := near_id_diffeo (d.chart_smooth hδ hδ1 hd hs0 le_rfl).1 hκ1' fun x => (hn x).1
  have G : d.Good δ e κ := ⟨hδ, hδ1, hd, hs0, hs0.M_le, he, hsm,
    fun x => by rw [he]; exact (hn x).2.1, fun x => (hn x).2.2, H1 d hd hs1⟩
  exact ⟨e, κ, hκ1, G, d.source_of_good G hκ1 nm⟩

namespace Data

variable {d : Data} {δ κ : ℝ} {e : Space ≃ₜ Space}

/-- The stream function is not constant, so `∂_z χ ≠ 0` at some interior point off the axis. -/
theorem exists_dz_chi (h : d.IsSol δ) : ∃ q : Pt, 0 < q.1 ∧ q.1 + q.2 ^ 2 < 1 ∧ dz d.χ q ≠ 0 := by
  obtain ⟨p, h0, h1, hw⟩ := h.rotates
  have hχ : d.χ p ≠ 0 := fun hc => hw (by
    show deriv d.Wp (p.1 * d.χ p) = 0
    rw [hc, mul_zero]; exact h.wp0)
  have hs : 0 ≤ 1 - p.1 := by nlinarith [sq_nonneg p.2]
  have hlt : p.2 < Real.sqrt (1 - p.1) := Real.lt_sqrt_of_sq_lt (by linarith)
  have hlt' : -Real.sqrt (1 - p.1) < p.2 := Real.neg_sqrt_lt_of_sq_lt (by linarith)
  have hd : ∀ z : ℝ, HasDerivAt (fun z : ℝ => d.χ (p.1, z)) (dz d.χ (p.1, z)) z := fun z =>
    HasFDerivAt.comp_hasDerivAt z ((h.smχ.differentiable (by simp) (p.1, z)).hasFDerivAt)
      ((hasDerivAt_const z p.1).prodMk (hasDerivAt_id z))
  obtain ⟨c, hc, hE⟩ := exists_hasDerivAt_eq_slope (fun z : ℝ => d.χ (p.1, z)) (fun z => dz d.χ (p.1, z)) hlt
    (fun z _ => (hd z).continuousAt.continuousWithinAt) (fun z _ => hd z)
  have hq : c ^ 2 < 1 - p.1 := by
    have := Real.sq_sqrt hs
    nlinarith [hc.1, hc.2]
  refine ⟨(p.1, c), h0, by show p.1 + c ^ 2 < 1; linarith, ?_⟩
  have hb : d.χ (p.1, Real.sqrt (1 - p.1)) = 0 :=
    h.bχ _ h0.le (by show p.1 + Real.sqrt (1 - p.1) ^ 2 = 1; rw [Real.sq_sqrt hs]; ring)
  show dz d.χ (p.1, c) ≠ 0
  rw [hE]
  simp only [hb, zero_sub]
  exact div_ne_zero (neg_ne_zero.2 hχ) (sub_ne_zero.2 hlt.ne')

/-- The flow is not a pure rotation. -/
theorem cl_meridional (g : d.Good δ e κ) (hκ : κ ≤ 1 / 100) : ∃ x ∈ (d.src δ e).interior,
    x 0 * (d.src δ e).velocity x 1 + x 1 * (d.src δ e).velocity x 2 ≠ 0 ∨ (d.src δ e).velocity x 3 ≠ 0 := by
  obtain ⟨p, hp, hp1, hχ⟩ := exists_dz_chi g.sol
  set y : Space := ![Real.sqrt p.1, 0, p.2] with hy
  have hsp : 0 < Real.sqrt p.1 := Real.sqrt_pos.2 hp
  have hpc : pc y = p := by
    refine Prod.ext ?_ rfl
    show Real.sqrt p.1 ^ 2 + 0 ^ 2 = p.1
    rw [Real.sq_sqrt hp.le]; ring
  have hsy : sq y < 1 := by
    have : sq y = (pc y).1 + (pc y).2 ^ 2 := rfl
    rw [this, hpc]; exact hp1
  refine ⟨e y, ?_, ?_⟩
  · show sq (e.symm (e y)) - 1 < 0
    rw [e.symm_apply_apply]; linarith
  have hn : 0 < d.tp p + d.eps := add_pos_of_nonneg_of_pos (tp_nonneg g.sol hp.le hp1.le) g.sol.eps_pos
  have hv : (d.src δ e).velocity (e y) = (Real.sqrt (d.tp p + d.eps))⁻¹ • (d.J δ y *ᵥ d.upre y) := by
    show (Real.sqrt (d.tp (pc (e.symm (e y))) + d.eps))⁻¹ • (d.J δ (e.symm (e y)) *ᵥ d.upre (e.symm (e y))) = _
    rw [e.symm_apply_apply, hpc]
  have hs : (Real.sqrt (d.tp p + d.eps))⁻¹ ≠ 0 := (inv_pos.mpr (Real.sqrt_pos.mpr hn)).ne'
  have hU : IsUnit (d.J δ y).det := isUnit_iff_ne_zero.mpr (MatchA_det_J g hκ _)
  have inj : ∀ a b : Vector, d.J δ y *ᵥ a = d.J δ y *ᵥ b → a = b := fun a b h => by
    have := congrArg (fun v => (d.J δ y)⁻¹ *ᵥ v) h
    simpa only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hU, Matrix.one_mulVec] using this
  have hax : d.J δ y *ᵥ axialGenerator y = axialGenerator (e y) := by
    rw [g.he]; exact jac_axial g.hδ g.hδ1 g.sol g.small le_rfl y
  have ht : d.J δ y *ᵥ ![1, 0, 0, 0] = ![1, 0, 0, 0] := by
    funext i
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    fin_cases i <;> simp [J, jac, stationaryPartial] <;> rfl
  rw [hv]
  generalize e y = X at hax ⊢
  by_contra hcon
  rw [not_or, not_not, not_not] at hcon
  obtain ⟨c1, c2⟩ := hcon
  simp only [Pi.smul_apply, smul_eq_mul] at c1 c2
  set w : Vector := d.J δ y *ᵥ d.upre y with hw
  have c3 : w 3 = 0 := (mul_eq_zero.1 c2).resolve_left hs
  have c4 : X 0 * w 1 + X 1 * w 2 = 0 := by
    have c5 : (Real.sqrt (d.tp p + d.eps))⁻¹ * (X 0 * w 1 + X 1 * w 2) = 0 := by linear_combination c1
    exact (mul_eq_zero.1 c5).resolve_left hs
  have hN : X 0 ^ 2 + X 1 ^ 2 ≠ 0 := fun h => by
    have h0 : X 0 = 0 := by nlinarith [sq_nonneg (X 0), sq_nonneg (X 1)]
    have h1 : X 1 = 0 := by nlinarith [sq_nonneg (X 0), sq_nonneg (X 1)]
    have h2 : axialGenerator X = 0 := by
      funext i; fin_cases i <;> simp [axialGenerator, h0, h1]
    have h3 : axialGenerator y = 0 := inj _ _ (by rw [hax, h2, Matrix.mulVec_zero])
    exact hsp.ne' (congrFun h3 2)
  set b : ℝ := (X 0 * w 2 - X 1 * w 1) / (X 0 ^ 2 + X 1 ^ 2) with hb
  have key : w = w 0 • ![1, 0, 0, 0] + b • axialGenerator X := by
    funext i
    fin_cases i
    · simp [axialGenerator]
    · show w 1 = w 0 * 0 + b * -X 1
      rw [hb]; field_simp; linear_combination X 0 * c4
    · show w 2 = w 0 * 0 + b * X 0
      rw [hb]; field_simp; linear_combination X 1 * c4
    · show w 3 = w 0 * 0 + b * 0
      rw [c3]; ring
  have h5 : d.upre y = w 0 • ![1, 0, 0, 0] + b • axialGenerator y := inj _ _ (by
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, ht, hax, ← hw]; exact key)
  have h6 : d.upre y 1 = 0 := by
    rw [h5]
    show w 0 * 0 + b * -(0:ℝ) = 0
    ring
  have h7 : d.upre y 1 = dz d.χ p / (d.R p * d.m p) * Real.sqrt p.1 := by
    simp only [upre, hpc, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [show y 1 = 0 from rfl, show y 0 = Real.sqrt p.1 from rfl]; ring
  rw [h7] at h6
  have hm : d.m p ≠ 0 := (Real.exp_pos _).ne'
  exact mul_ne_zero (div_ne_zero hχ (mul_ne_zero (g.sol.R_pos p).ne' hm)) hsp.ne' h6

/-- The body differs little from the unit ball. -/
theorem cl_size (g : d.Good δ e κ) (hκ : κ ≤ 1 / 100) (x : Space) : |sq x - sq (e.symm x)| ≤ 1 / 10 * (1 + sq (e.symm x)) := by
  have h := g.near (e.symm x)
  rw [e.apply_symm_apply] at h
  generalize e.symm x = y at *
  have hi : ∀ i, |x i - y i| ≤ 1 / 100 := fun i => ((norm_le_pi_norm (x - y) i).trans h).trans hκ
  have k : ∀ i, |x i ^ 2 - y i ^ 2| ≤ 1 / 100 * (1 + 2 * y i ^ 2) := fun i => by
    have a := hi i
    have b : |2 * y i + (x i - y i)| ≤ 1 + 2 * y i ^ 2 := by
      obtain ⟨a1, a2⟩ := abs_le.1 a
      rw [abs_le]
      constructor <;> linarith [sq_nonneg (2 * y i - 1), sq_nonneg (2 * y i + 1)]
    rw [show x i ^ 2 - y i ^ 2 = (x i - y i) * (2 * y i + (x i - y i)) by ring, abs_mul]
    exact mul_le_mul a b (abs_nonneg _) (by norm_num)
  obtain ⟨a0, b0⟩ := abs_le.1 (k 0)
  obtain ⟨a1, b1⟩ := abs_le.1 (k 1)
  obtain ⟨a2, b2⟩ := abs_le.1 (k 2)
  rw [abs_le]
  unfold sq
  constructor <;> linarith [sq_nonneg (y 0), sq_nonneg (y 1), sq_nonneg (y 2)]

end Data

/-- **A source for every small mass.** For every `M` in `(0, M0)` there is a source of the Kerr metric with mass `M` and spin
parameter `a = j M` such that `p = ρ - ρ_s` with `ρ_s = (3M/4π)(1 - 16M/5) > 0`, the pressure is positive at every interior point,
the velocity has a non-zero component in the meridional plane at some interior point (so the flow is not a pure rotation), and
the body lies between the balls `|x|² ≤ 1/2` and `|x|² ≤ 6/5`. -/
theorem kerrSource_family : ∃ M0 > 0, ∀ M : ℝ, 0 < M → M < M0 → ∃ s : Source, s.IsKerrSource ∧ s.mass = M ∧ s.spin = Spin.j * M ∧
    (0 < 3 * M / (4 * Real.pi) * (1 - 16 * M / 5) ∧
      ∀ ρ, s.eos ρ = ρ - 3 * M / (4 * Real.pi) * (1 - 16 * M / 5)) ∧
    (∀ x ∈ s.interior, 0 < s.pressure x) ∧
    (∃ x ∈ s.interior, x 0 * s.velocity x 1 + x 1 * s.velocity x 2 ≠ 0 ∨ s.velocity x 3 ≠ 0) ∧
    (∀ x : Space, x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ≤ 1 / 2 → x ∈ s.interior) ∧
    (∀ x ∈ s.body, x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ≤ 6 / 5) := by
  obtain ⟨C, δ, e1, h0, h1, he1, H⟩ := ExA.scaledExistence_e
  obtain ⟨ε, hε, HG⟩ := Data.good_of_small h0 h1
  obtain ⟨e2, he2, H2⟩ := Scaled.isSol_of_solves' C δ h0
  obtain ⟨e3, he3, H3⟩ := Scaled.small_of_bounded' C δ hε
  obtain ⟨e4, he4, H4⟩ := Scaled.twoP_lower C δ
  refine ⟨min (min e1 e2) (min e3 e4), lt_min (lt_min he1 he2) (lt_min he3 he4), fun M hM hlt => ?_⟩
  obtain ⟨⟨l1, l2⟩, l3, l4⟩ : (M < e1 ∧ M < e2) ∧ M < e3 ∧ M < e4 := by simpa only [lt_min_iff] using hlt
  obtain ⟨S, hS, hE⟩ := H M hM l1
  have sol := H2 M hM l2 S hS hE
  obtain ⟨e, κ, hκ, g, hK⟩ := HG _ sol (H3 M hM l3 S hS)
  refine ⟨(S.toData M).src δ e, hK, rfl, rfl, ⟨sol.eps_pos, fun ρ => rfl⟩, fun x hx => ?_, Data.cl_meridional g hκ,
    fun x hx => ?_, fun x hx => ?_⟩
  · have hx1 : sq (e.symm x) - 1 < 0 := hx
    have hx2 : (Data.pc (e.symm x)).1 + (Data.pc (e.symm x)).2 ^ 2 = sq (e.symm x) := rfl
    have := Data.tp_lower sol (H4 M hM l4 S hS hE) (p := Data.pc (e.symm x))
      (by simp only [Data.pc]; positivity) (by linarith)
    have hc : 0 < 3 * M / (4 * Real.pi) * M ^ 2 := by positivity
    have := mul_pos hc (show 0 < 1 - (Data.pc (e.symm x)).1 - (Data.pc (e.symm x)).2 ^ 2 by linarith)
    show 0 < (S.toData M).tp (Data.pc (e.symm x)) / 2
    linarith
  · have h := (abs_le.1 (Data.cl_size g hκ x)).1
    have h' : sq x ≤ 1 / 2 := hx
    show sq (e.symm x) - 1 < 0
    linarith
  · have h := (abs_le.1 (Data.cl_size g hκ x)).2
    have h' : sq (e.symm x) - 1 ≤ 0 := hx
    show sq x ≤ 6 / 5
    linarith

end

end KerrPerfectFluid

/-- The registered theorem of PC-46 under its registered name. -/
theorem exists_regularKerrSource : ∃ s : KerrPerfectFluid.Source, s.IsKerrSource :=
  letI : KerrPerfectFluid.Spin := ⟨1, one_pos⟩; KerrPerfectFluid.exists_kerrSource
