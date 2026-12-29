import KerrSource.Core.Real.Evaluation

/-! # Vanishing rows are the equations of `Data` in the interior -/

open Polynomial Set
open Filter Topology
open scoped ENNReal NNReal ContDiff

namespace KerrPerfectFluid

variable [Spin]

namespace ExA

noncomputable section

def U0r (p : Pt) : ℝ := (p.1 + p.2 ^ 2 - 3) / 2
def U1r (p : Pt) : ℝ := 9 / 10 * (p.1 + p.2 ^ 2) - 9 / 20 * (p.1 + p.2 ^ 2) ^ 2 - 9 / 20
/-- `|∇(y a)|²/y`. -/
def Gyr (a : Pt → ℝ) (p : Pt) : ℝ := p.1 * gdot a a p + 8 * p.1 * a p * dy a p + 4 * a p ^ 2

/-- What is needed of the scaled functions at a point: `u2 = U₁ + e uf`, `q = (q2)^{1/2} = e^{-e}(1 + e³ ϑ) + e² Qf`, `L = s L1f`. -/
structure SReg (S : Scaled) (e th : ℝ) (uf : Pt → ℝ) (Qf L1f : ℝ → ℝ) (p : Pt) : Prop where
  e0 : 0 < e
  e1 : e < 1 / 10
  hu : ∀ᶠ x in 𝓝 p, S.u2 x = U1r x + e * uf x
  sm : ContDiffAt ℝ 3 uf p ∧ ContDiffAt ℝ 3 S.α p ∧ ContDiffAt ℝ 3 S.bh p ∧ ContDiffAt ℝ 3 S.kh p ∧ ContDiffAt ℝ 3 S.χ p
  /-- only near the segment: the laws are power series with a finite radius of convergence -/
  smL : ∀ s ∈ uIcc 0 (p.1 * S.χ p), ContDiffAt ℝ 2 Qf s ∧ ContDiffAt ℝ 2 L1f s
  hq : ∀ᶠ s in 𝓝ˢ (uIcc 0 (p.1 * S.χ p)), 0 < Real.exp (-e) * (1 + e ^ 3 * th) + e ^ 2 * Qf s ∧
    S.q2 e s = (Real.exp (-e) * (1 + e ^ 3 * th) + e ^ 2 * Qf s) ^ 2
  hL : ∀ᶠ s in 𝓝ˢ (uIcc 0 (p.1 * S.χ p)), S.L s = s * L1f s
  small : |e ^ 2 * S.bh p| < 1

/-- The entries of the interior rows at the point `p`. -/
structure IVal (S : Scaled) (e th : ℝ) (uf : Pt → ℝ) (Qf L1f : ℝ → ℝ) (p : Pt) (x : IA ℝ) : Prop where
  c : x.e = e ∧ 0 < x.cs ∧ x.cs ^ 2 = 1 - 16 * e / 5 ∧ x.y = p.1 ∧ x.th = th
  v : x.U0 = U0r p ∧ x.U1 = U1r p ∧ x.u = uf p ∧ x.bh = S.bh p ∧ x.kh = S.kh p ∧ x.al = S.α p ∧ x.ch = S.χ p
  l : x.L1 = L1f (p.1 * S.χ p) ∧ x.Lp = deriv S.L (p.1 * S.χ p) ∧ x.Q = Qf (p.1 * S.χ p) ∧ x.Qp = deriv Qf (p.1 * S.χ p) ∧
    p.1 * S.χ p * x.J = (∫ s in (0:ℝ)..(p.1 * S.χ p), Qf s) ∧ (p.1 * S.χ p) ^ 2 * x.I2 = ∫ s in (0:ℝ)..(p.1 * S.χ p), S.L s
  ga : x.gaU0 = gdot S.α U0r p ∧ x.gaU1 = gdot S.α U1r p ∧ x.gau = gdot S.α uf p ∧ x.gab = gdot S.α S.bh p
  gb : x.gbU0 = gdot S.bh U0r p ∧ x.gbU1 = gdot S.bh U1r p ∧ x.gbu = gdot S.bh uf p ∧ x.gcb = gdot S.χ S.bh p
  gU : x.g00 = gdot U0r U0r p ∧ x.g01 = gdot U0r U1r p ∧ x.g0u = gdot U0r uf p ∧ x.g11 = gdot U1r U1r p ∧ x.g1u = gdot U1r uf p ∧
    x.guu = gdot uf uf p
  gy : x.Gya = Gyr S.α p ∧ x.Gyc = Gyr S.χ p
  y1 : x.yU0 = dy U0r p ∧ x.yU1 = dy U1r p ∧ x.yu = dy uf p ∧ x.yb = dy S.bh p
  la : x.LU0 = Lap 3 U0r p ∧ x.LU1 = Lap 3 U1r p ∧ x.Lu = Lap 3 uf p ∧ x.Lb = Lap 4 S.bh p ∧ x.Lk = Lap 2 S.kh p ∧ x.La = Lap 5 S.α p ∧
    x.Lc = Lap 5 S.χ p

namespace RealRowsI

/-! ## Laws: derivatives of primitives -/

private theorem near_seg {P : ℝ → Prop} {s0 : ℝ} (h : ∀ᶠ s in 𝓝ˢ (uIcc 0 s0), P s) : ∀ᶠ s in 𝓝 s0, ∀ᶠ t in 𝓝ˢ (uIcc 0 s), P t := by
  obtain ⟨U, hU, hs, hP⟩ := eventually_nhdsSet_iff_exists.1 h
  obtain ⟨δ, hδ, hδU⟩ := isCompact_uIcc.exists_thickening_subset_open hU hs
  filter_upwards [Metric.ball_mem_nhds s0 hδ] with s hs'
  refine eventually_nhdsSet_iff_exists.2 ⟨U, hU, fun t ht => hδU ?_, hP⟩
  rw [Metric.mem_thickening_iff]
  rw [← segment_eq_uIcc, segment_eq_image] at ht
  obtain ⟨θ, ⟨h0, h1⟩, rfl⟩ := ht
  refine ⟨θ * s0, ?_, ?_⟩
  · rw [← segment_eq_uIcc, segment_eq_image]
    exact ⟨θ, ⟨h0, h1⟩, by simp⟩
  · rw [Metric.mem_ball, Real.dist_eq] at hs'
    rw [Real.dist_eq]
    have : (1 - θ) • (0:ℝ) + θ • s - θ * s0 = θ * (s - s0) := by simp; ring
    rw [this, abs_mul, abs_of_nonneg h0]
    exact (mul_le_of_le_one_left (abs_nonneg _) h1).trans_lt hs'

private theorem ftc {f : ℝ → ℝ} {s0 : ℝ} (h : ∀ᶠ s in 𝓝ˢ (uIcc 0 s0), ContinuousAt f s) :
    ∀ᶠ s in 𝓝 s0, HasDerivAt (fun x => ∫ t in (0:ℝ)..x, f t) (f s) s := by
  filter_upwards [near_seg h] with s hs
  obtain ⟨U, hU, hs', hP⟩ := eventually_nhdsSet_iff_exists.1 hs
  have hc : ContinuousOn f U := fun x hx => (hP x hx).continuousWithinAt
  exact intervalIntegral.integral_hasDerivAt_right (hc.mono hs').intervalIntegrable
    (hc.stronglyMeasurableAtFilter hU s (hs' right_mem_uIcc)) (hP s (hs' right_mem_uIcc))

private theorem prim {f : ℝ → ℝ} {s0 c : ℝ} (k : ℝ) (hc : 0 < c) (h : ∀ᶠ s in 𝓝ˢ (uIcc 0 s0), ContinuousAt f s) :
    deriv (fun x => k * ∫ t in (0:ℝ)..(x / c), f t) =ᶠ[𝓝 (c * s0)] fun x => k / c * f (x / c) := by
  have h1 : Tendsto (fun x => x / c) (𝓝 (c * s0)) (𝓝 s0) := by
    have : ContinuousAt (fun x => x / c) (c * s0) := by fun_prop
    rwa [ContinuousAt, mul_div_cancel_left₀ _ hc.ne'] at this
  filter_upwards [h1.eventually (ftc h)] with x hx
  have h2 : HasDerivAt (fun x : ℝ => x / c) (1 / c) x := (hasDerivAt_id x).div_const c
  have h3 := (hx.comp x h2).const_mul k
  rw [show (fun x => k * ∫ t in (0:ℝ)..(x / c), f t) = fun y => k * ((fun x => ∫ t in (0:ℝ)..x, f t) ∘ fun x => x / c) y from rfl, h3.deriv]
  ring

private theorem prim2 {f g : ℝ → ℝ} {s0 c g' : ℝ} (k : ℝ) (hc : 0 < c) (h : ∀ᶠ s in 𝓝ˢ (uIcc 0 s0), ContinuousAt f s) (hfg : f =ᶠ[𝓝 s0] g)
    (hg : HasDerivAt g g' s0) : deriv (deriv fun x => k * ∫ t in (0:ℝ)..(x / c), f t) (c * s0) = k / c * (g' / c) := by
  rw [(prim k hc h).deriv_eq]
  have h1 : Tendsto (fun x => x / c) (𝓝 (c * s0)) (𝓝 s0) := by
    have : ContinuousAt (fun x => x / c) (c * s0) := by fun_prop
    rwa [ContinuousAt, mul_div_cancel_left₀ _ hc.ne'] at this
  have h0 : (fun x => k / c * f (x / c)) =ᶠ[𝓝 (c * s0)] fun x => k / c * g (x / c) := by
    filter_upwards [h1.eventually hfg] with x hx
    rw [hx]
  rw [h0.deriv_eq]
  have h2 : HasDerivAt (fun x : ℝ => x / c) (1 / c) (c * s0) := (hasDerivAt_id _).div_const c
  have hg' : HasDerivAt g g' (c * s0 / c) := by rwa [mul_div_cancel_left₀ _ hc.ne']
  have h3 := (hg'.comp (c * s0) h2).const_mul (k / c)
  rw [show (fun x => k / c * g (x / c)) = fun y => k / c * (g ∘ fun x => x / c) y from rfl, h3.deriv]
  ring

end RealRowsI

open RealRowsI

section int

variable {S : Scaled} {e th : ℝ} {uf : Pt → ℝ} {Qf L1f : ℝ → ℝ} {p : Pt} {x : IA ℝ}

/-- The laws and the quadratic expressions of `Data` in scaled form. -/
theorem laws_val (h : SReg S e th uf Qf L1f p) (hp : 0 < p.1) (hx : IVal S e th uf Qf L1f p x) :
    let d := S.toData e; let q := Real.exp (-e) * (1 + e ^ 3 * th) + e ^ 2 * x.Q; let I1 := Real.exp (-e) * (1 + e ^ 3 * th) + e ^ 2 * x.J
    d.wt p = -Real.sqrt (Scaled.epss e) * q ∧ d.wp p = Scaled.c0 e * (p.1 * x.ch) * x.L1 ∧
    d.wt1 p = -Real.sqrt (Scaled.epss e) * e ^ 2 * x.Qp / Scaled.c0 e ∧ d.wp1 p = x.Lp ∧
    d.Wt (d.ψ p) = -Scaled.c0 e * Real.sqrt (Scaled.epss e) * (p.1 * x.ch) * I1 ∧ d.Wp (d.ψ p) = Scaled.c0 e ^ 2 * (p.1 * x.ch) ^ 2 * x.I2 := by
  intro d q I1
  obtain ⟨-, -, -, -, -, -, hch⟩ := hx.v
  obtain ⟨l1, l2, l3, l4, l5, l6⟩ := hx.l
  have he := h.e0
  set s0 := p.1 * S.χ p with hs0
  have hc : 0 < Scaled.c0 e := mul_pos (Real.sqrt_pos.2 (by positivity)) he
  have hψ : d.ψ p = Scaled.c0 e * s0 := by show p.1 * (Scaled.c0 e * S.χ p) = _; ring
  set qt : ℝ → ℝ := fun s => Real.exp (-e) * (1 + e ^ 3 * th) + e ^ 2 * Qf s with hqt
  have hsq : ∀ᶠ s in 𝓝ˢ (uIcc 0 s0), Real.sqrt (S.q2 e s) = qt s := h.hq.mono fun s hs => by rw [hs.2, Real.sqrt_sq hs.1.le]
  have hQc : ∀ᶠ s in 𝓝ˢ (uIcc 0 s0), ContinuousAt Qf s ∧ ContinuousAt L1f s := eventually_nhdsSet_iff_forall.2 fun s hs =>
    (((h.smL s hs).1.eventually (by simp)).and ((h.smL s hs).2.eventually (by simp))).mono fun t ht => ⟨ht.1.continuousAt, ht.2.continuousAt⟩
  have hqc : ∀ᶠ s in 𝓝ˢ (uIcc 0 s0), ContinuousAt (fun s => Real.sqrt (S.q2 e s)) s := by
    filter_upwards [hsq.eventually_nhdsSet, hQc] with s h1 h2
    refine ContinuousAt.congr (f := qt) ?_ (h1.mono fun t ht => ht.symm)
    exact continuousAt_const.add (continuousAt_const.mul h2.1)
  have hLc : ∀ᶠ s in 𝓝ˢ (uIcc 0 s0), ContinuousAt S.L s := by
    filter_upwards [h.hL.eventually_nhdsSet, hQc] with s h1 h2
    exact ContinuousAt.congr (f := fun s => s * L1f s) (continuousAt_id.mul h2.2) (h1.mono fun t ht => ht.symm)
  have in0 : s0 ∈ uIcc 0 s0 := right_mem_uIcc
  have hQd : HasDerivAt Qf (deriv Qf s0) s0 := ((h.smL s0 in0).1.differentiableAt (by simp)).hasDerivAt
  have hqd : HasDerivAt qt (e ^ 2 * deriv Qf s0) s0 := (hQd.const_mul (e ^ 2)).const_add _
  have hsq0 : (fun s => Real.sqrt (S.q2 e s)) =ᶠ[𝓝 s0] qt := (eventually_nhdsSet_iff_forall.1 hsq) s0 in0
  have hL0 : S.L =ᶠ[𝓝 s0] fun s => s * L1f s := (eventually_nhdsSet_iff_forall.1 h.hL) s0 in0
  have hLd : HasDerivAt S.L (deriv S.L s0) s0 := by
    refine DifferentiableAt.hasDerivAt (DifferentiableAt.congr_of_eventuallyEq ?_ hL0)
    exact differentiableAt_id.mul ((h.smL s0 in0).2.differentiableAt (by simp))
  have p1 := (prim (-(Real.sqrt (Scaled.epss e) * Scaled.c0 e)) hc hqc).eq_of_nhds
  have p2 := (prim (Scaled.c0 e ^ 2) hc hLc).eq_of_nhds
  have p3 := prim2 (-(Real.sqrt (Scaled.epss e) * Scaled.c0 e)) hc hqc hsq0 hqd
  have p4 := prim2 (Scaled.c0 e ^ 2) hc hLc EventuallyEq.rfl hLd
  have hdiv : Scaled.c0 e * s0 / Scaled.c0 e = s0 := mul_div_cancel_left₀ _ hc.ne'
  have onseg : ∀ s ∈ uIcc 0 s0, Real.sqrt (S.q2 e s) = qt s := fun s hs => ((eventually_nhdsSet_iff_forall.1 hsq) s hs).self_of_nhds
  have hQi : IntervalIntegrable Qf MeasureTheory.volume 0 s0 :=
    ContinuousOn.intervalIntegrable fun s hs => ((h.smL s hs).1.continuousAt).continuousWithinAt
  have hint : ∫ s in (0:ℝ)..s0, Real.sqrt (S.q2 e s) = s0 * I1 := by
    rw [intervalIntegral.integral_congr (g := qt) onseg, hqt, intervalIntegral.integral_add (by simp) (hQi.const_mul _),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, ← l5]
    simp only [sub_zero, smul_eq_mul]; ring
  rw [hch]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · show deriv (fun x => -(Real.sqrt (Scaled.epss e) * Scaled.c0 e) * ∫ s in (0:ℝ)..(x / Scaled.c0 e), Real.sqrt (S.q2 e s)) (d.ψ p) = _
    rw [hψ, p1]
    have hqv : qt s0 = q := by show _ + e ^ 2 * Qf s0 = _ + e ^ 2 * x.Q; rw [l3]
    rw [hdiv, onseg s0 in0, hqv]
    field_simp
  · show deriv (fun x => Scaled.c0 e ^ 2 * ∫ s in (0:ℝ)..(x / Scaled.c0 e), S.L s) (d.ψ p) = _
    rw [hψ, p2]
    rw [hdiv, hL0.eq_of_nhds, l1]
    field_simp
    rw [hs0]; ring
  · show deriv (deriv (fun x => -(Real.sqrt (Scaled.epss e) * Scaled.c0 e) * ∫ s in (0:ℝ)..(x / Scaled.c0 e), Real.sqrt (S.q2 e s))) (d.ψ p) = _
    rw [hψ, p3, l4]
    field_simp
  · show deriv (deriv (fun x => Scaled.c0 e ^ 2 * ∫ s in (0:ℝ)..(x / Scaled.c0 e), S.L s)) (d.ψ p) = _
    rw [hψ, p4, l2]
    field_simp
  · show -(Real.sqrt (Scaled.epss e) * Scaled.c0 e) * ∫ s in (0:ℝ)..(d.ψ p / Scaled.c0 e), Real.sqrt (S.q2 e s) = _
    rw [hψ, hdiv, hint]; ring
  · show Scaled.c0 e ^ 2 * ∫ s in (0:ℝ)..(d.ψ p / Scaled.c0 e), S.L s = _
    rw [hψ, hdiv, ← l6]; ring
/-- The truncated exponentials and inverses converge. -/
theorem trunc_lim (a b : ℝ) (hb : |b| < 1) : Tendsto (fun K => tE K a * a ^ 3) atTop (𝓝 (Real.exp a - 1 - a - a ^ 2 / 2)) ∧
    Tendsto (fun K => tI K b) atTop (𝓝 (1 / (1 + b))) := by
  constructor
  · have h1 := NormedSpace.expSeries_div_hasSum_exp a
    rw [← Real.exp_eq_exp_ℝ, ← hasSum_nat_add_iff' 3] at h1
    have h2 := h1.tendsto_sum_nat
    have e : Real.exp a - ∑ i ∈ Finset.range 3, a ^ i / (i.factorial : ℝ) = Real.exp a - 1 - a - a ^ 2 / 2 := by
      simp [Finset.sum_range_succ, Nat.factorial]; ring
    rw [e] at h2
    refine h2.congr fun K => ?_
    rw [tE, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [smul_eq_mul, pow_add]; ring
  · have h1 := (hasSum_geometric_of_norm_lt_one (ξ := -b) (by rwa [norm_neg, Real.norm_eq_abs])).tendsto_sum_nat
    rw [sub_neg_eq_add, ← one_div] at h1
    exact h1

namespace RealRowsI

/-! ## Linear combinations -/

private theorem ev_diff {f : Pt → ℝ} {p : Pt} (h : ContDiffAt ℝ 3 f p) : ∀ᶠ x in 𝓝 p, DifferentiableAt ℝ f x :=
  (h.eventually (by simp)).mono fun x hx => hx.differentiableAt (by simp)
private theorem d_cd {f : Pt → ℝ} {p : Pt} (h : ContDiffAt ℝ 3 f p) (v : Pt) : DifferentiableAt ℝ (fun x => fderiv ℝ f x v) p := by
  have h1 : ContDiffAt ℝ 2 (fderiv ℝ f) p := h.fderiv_right (by norm_num)
  exact (h1.differentiableAt (by simp)).clm_apply (differentiableAt_const v)
private theorem lin_dy (a b : ℝ) {f g : Pt → ℝ} {p : Pt} (hf : ContDiffAt ℝ 3 f p) (hg : ContDiffAt ℝ 3 g p) :
    dy (fun x => a * f x + b * g x) =ᶠ[𝓝 p] fun x => a * dy f x + b * dy g x := by
  filter_upwards [ev_diff hf, ev_diff hg] with x h1 h2
  simp only [dy]
  rw [fderiv_fun_add (h1.const_mul a) (h2.const_mul b), fderiv_const_mul h1, fderiv_const_mul h2]; simp
private theorem lin_dz (a b : ℝ) {f g : Pt → ℝ} {p : Pt} (hf : ContDiffAt ℝ 3 f p) (hg : ContDiffAt ℝ 3 g p) :
    dz (fun x => a * f x + b * g x) =ᶠ[𝓝 p] fun x => a * dz f x + b * dz g x := by
  filter_upwards [ev_diff hf, ev_diff hg] with x h1 h2
  simp only [dz]
  rw [fderiv_fun_add (h1.const_mul a) (h2.const_mul b), fderiv_const_mul h1, fderiv_const_mul h2]; simp
private theorem lin_lap (n a b : ℝ) {f g : Pt → ℝ} {p : Pt} (hf : ContDiffAt ℝ 3 f p) (hg : ContDiffAt ℝ 3 g p) :
    Lap n (fun x => a * f x + b * g x) p = a * Lap n f p + b * Lap n g p := by
  have f1 : DifferentiableAt ℝ (dy f) p := d_cd hf _
  have f2 : DifferentiableAt ℝ (dz f) p := d_cd hf _
  have g1 : DifferentiableAt ℝ (dy g) p := d_cd hg _
  have g2 : DifferentiableAt ℝ (dz g) p := d_cd hg _
  have e1 : dy (dy (fun x => a * f x + b * g x)) p = a * dy (dy f) p + b * dy (dy g) p := by
    rw [dy, (lin_dy a b hf hg).fderiv_eq, fderiv_fun_add (f1.const_mul a) (g1.const_mul b), fderiv_const_mul f1, fderiv_const_mul g1]; simp [dy]
  have e2 : dz (dz (fun x => a * f x + b * g x)) p = a * dz (dz f) p + b * dz (dz g) p := by
    rw [dz, (lin_dz a b hf hg).fderiv_eq, fderiv_fun_add (f2.const_mul a) (g2.const_mul b), fderiv_const_mul f2, fderiv_const_mul g2]; simp [dz]
  rw [Lap, e1, e2, (lin_dy a b hf hg).eq_of_nhds, Lap, Lap]; ring

private theorem congr_all {f g : Pt → ℝ} {p : Pt} (h : f =ᶠ[𝓝 p] g) : dy f p = dy g p ∧ dz f p = dz g p ∧ ∀ n, Lap n f p = Lap n g p := by
  have h1 : dy f =ᶠ[𝓝 p] dy g := (h.fderiv (𝕜 := ℝ)).mono fun x hx => by simp only [dy, hx]
  have h2 : dz f =ᶠ[𝓝 p] dz g := (h.fderiv (𝕜 := ℝ)).mono fun x hx => by simp only [dz, hx]
  refine ⟨h1.eq_of_nhds, h2.eq_of_nhds, fun n => ?_⟩
  have h3 : dy (dy f) p = dy (dy g) p := by simp only [dy] at h1 ⊢; rw [h1.fderiv_eq]
  have h4 : dz (dz f) p = dz (dz g) p := by simp only [dz] at h2 ⊢; rw [h2.fderiv_eq]
  rw [Lap, Lap, h3, h4, h1.eq_of_nhds]

private theorem smul_all (a : ℝ) {f : Pt → ℝ} {p : Pt} (hf : ContDiffAt ℝ 3 f p) :
    dy (fun x => a * f x) p = a * dy f p ∧ dz (fun x => a * f x) p = a * dz f p ∧ ∀ n, Lap n (fun x => a * f x) p = a * Lap n f p := by
  have e : (fun x => a * f x) = fun x => a * f x + 0 * f x := by ext x; ring
  rw [e]
  refine ⟨?_, ?_, fun n => ?_⟩
  · rw [(lin_dy a 0 hf hf).eq_of_nhds]; ring
  · rw [(lin_dz a 0 hf hf).eq_of_nhds]; ring
  · rw [lin_lap n a 0 hf hf]; ring

private theorem lin3 (a b c : ℝ) {f g h : Pt → ℝ} {p : Pt} (hf : ContDiffAt ℝ 3 f p) (hg : ContDiffAt ℝ 3 g p) (hh : ContDiffAt ℝ 3 h p) :
    dy (fun x => a * f x + b * g x + c * h x) p = a * dy f p + b * dy g p + c * dy h p ∧
    dz (fun x => a * f x + b * g x + c * h x) p = a * dz f p + b * dz g p + c * dz h p ∧
    ∀ n, Lap n (fun x => a * f x + b * g x + c * h x) p = a * Lap n f p + b * Lap n g p + c * Lap n h p := by
  have hfg : ContDiffAt ℝ 3 (fun x => a * f x + b * g x) p := (contDiffAt_const.mul hf).add (contDiffAt_const.mul hg)
  have e : (fun x => a * f x + b * g x + c * h x) = fun x => 1 * (a * f x + b * g x) + c * h x := by ext x; ring
  rw [e]
  refine ⟨?_, ?_, fun n => ?_⟩
  · rw [(lin_dy 1 c hfg hh).eq_of_nhds, (lin_dy a b hf hg).eq_of_nhds]; ring
  · rw [(lin_dz 1 c hfg hh).eq_of_nhds, (lin_dz a b hf hg).eq_of_nhds]; ring
  · rw [lin_lap n 1 c hfg hh, lin_lap n a b hf hg]; ring

/-- `|∇(y f)|² = y Gy`. -/
private theorem gdot_y {f : Pt → ℝ} {p : Pt} (hf : DifferentiableAt ℝ f p) (c : ℝ) :
    gdot (fun x => x.1 * (c * f x)) (fun x => x.1 * (c * f x)) p = c ^ 2 * p.1 * Gyr f p := by
  have h1 : HasFDerivAt (fun x : Pt => x.1 * (c * f x)) _ p := (hasFDerivAt_fst (𝕜 := ℝ) (p := p)).mul (hf.hasFDerivAt.const_mul c)
  rw [gdot, Gyr, gdot]
  simp only [dy, dz, h1.fderiv]
  simp; ring

/-! ## Division by `e^k`, and the limit `K → ∞` -/

private theorem dval_eq (k : ℕ) (e : ℝ) : ∀ P : ℝ[X], (∀ j < k, P.coeff j = 0) → P.eval e = e ^ k * dval k P e := by
  induction k with
  | zero => intro P _; simp [dval]
  | succ k ih =>
    intro P hP
    have h1 := ih P.divX fun j hj => by rw [coeff_divX]; exact hP _ (by omega)
    have h2 : P.eval e = P.divX.eval e * e + P.coeff 0 := by
      conv_lhs => rw [← divX_mul_X_add P]
      simp
    rw [h2, h1, hP 0 (by omega), dval, dval, Function.iterate_succ_apply]; ring

def bl (x : IA ℝ) (K : ℕ) : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ :=
  ((x.q K).eval x.e, (x.I1 K).eval x.e, (x.F K).eval x.e, (x.Fi K).eval x.e, (x.k2 K).eval x.e, (x.Di K).eval x.e)
/-- The limits. -/
def blim (x : IA ℝ) : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ :=
  (Real.exp (-x.e) * (1 + x.e ^ 3 * x.th) + x.e ^ 2 * x.Q, Real.exp (-x.e) * (1 + x.e ^ 3 * x.th) + x.e ^ 2 * x.J,
    Real.exp (2 * x.e * x.upv), Real.exp (-2 * x.e * x.upv), Real.exp (2 * x.e ^ 2 * x.kh), 1 / (1 + x.e ^ 2 * x.bh))

private theorem xp_lim {p : ℝ[X]} {e a : ℝ} (h : p.eval e = a) :
    Tendsto (fun K => (xp p (tE K a)).eval e) atTop (𝓝 (Real.exp a)) := by
  have h1 := ((trunc_lim a 0 (by simp)).1).const_add (1 + a + a ^ 2 / 2)
  rw [show 1 + a + a ^ 2 / 2 + (Real.exp a - 1 - a - a ^ 2 / 2) = Real.exp a by ring] at h1
  refine h1.congr fun K => ?_
  simp only [xp, eval_add, eval_one, eval_smul, eval_pow, eval_mul, eval_C, h, smul_eq_mul]; ring

theorem bl_lim (x : IA ℝ) (h : |x.e ^ 2 * x.bh| < 1) : Tendsto (bl x) atTop (𝓝 (blim x)) := by
  have hup : x.up.eval x.e = x.upv := by simp only [IA.up, IA.upv, eval_add, eval_mul, eval_C, eval_X, eval_pow]
  have q0 : Tendsto (fun K => (x.q0 K).eval x.e) atTop (𝓝 (Real.exp (-x.e) * (1 + x.e ^ 3 * x.th))) := by
    refine ((xp_lim (p := -X) (e := x.e) (a := -x.e) (by simp)).mul_const _).congr fun K => ?_
    simp only [IA.q0, eval_mul, eval_add, eval_one, eval_pow, eval_X, eval_C]
  refine (q0.add_const _ |>.congr fun K => ?_).prodMk_nhds ((q0.add_const _ |>.congr fun K => ?_).prodMk_nhds
    ((xp_lim ?_).prodMk_nhds ((xp_lim ?_).prodMk_nhds ((xp_lim ?_).prodMk_nhds ?_))))
  · simp only [IA.q, eval_mul, eval_add, eval_pow, eval_X, eval_C]
  · simp only [IA.I1, eval_mul, eval_add, eval_pow, eval_X, eval_C]
  · simp only [eval_mul, eval_X, hup]; simp
  · simp only [eval_mul, eval_X, hup]; simp
  · simp only [eval_mul, eval_X, eval_pow, eval_C]; simp
  · have h1 := (((trunc_lim 0 _ h).2).const_mul (x.e ^ 2 * x.bh)).const_sub 1
    have h2 : 1 + x.e ^ 2 * x.bh ≠ 0 := by have := (abs_lt.1 h).1; linarith
    rw [show 1 - x.e ^ 2 * x.bh * (1 / (1 + x.e ^ 2 * x.bh)) = 1 / (1 + x.e ^ 2 * x.bh) by field_simp; ring] at h1
    refine h1.congr fun K => ?_
    simp only [IA.Di, eval_mul, eval_sub, eval_one, eval_pow, eval_X, eval_C]; ring

end RealRowsI

open RealRowsI

/-- The quantities of `Data` at `p`, in terms of the entries; `k = (3e/4π)^{1/2}`. -/
structure DV (d : Data) (p : Pt) (x : IA ℝ) (k q I1 Fv k2 D : ℝ) : Prop where
  kπ : Real.pi = 3 * x.e / (4 * k ^ 2)
  k0 : 0 < k
  e0 : 0 < x.e
  y0 : 0 < x.y
  F0 : 0 < Fv
  D0 : 0 < D
  c0 : 0 < x.cs
  cs : x.cs ^ 2 = 1 - 16 * x.e / 5
  y : p.1 = x.y
  dD : D = 1 + x.e ^ 2 * x.bh
  F : d.F p = Fv
  m : d.m p = k2 / Fv
  R : d.R p = D
  Y : d.Ysq p = x.y * D ^ 2
  eps : d.eps = k ^ 2 * x.cs ^ 2
  om : d.om p = x.y * (x.e ^ 2 * x.al)
  al : d.α p = x.e ^ 2 * x.al
  chi : d.χ p = k * x.e * x.ch
  wt : d.wt p = -(k * x.cs) * q
  wp : d.wp p = k * x.e * (x.y * x.ch) * x.L1
  wt1 : d.wt1 p = -(k * x.cs) * x.e ^ 2 * x.Qp / (k * x.e)
  wp1 : d.wp1 p = x.Lp
  Wt : d.Wt (d.ψ p) = -(k * x.e) * (k * x.cs) * (x.y * x.ch) * I1
  Wp : d.Wp (d.ψ p) = (k * x.e) ^ 2 * (x.y * x.ch) ^ 2 * x.I2
  goo : gdot d.om d.om p = x.e ^ 4 * x.y * x.Gya
  gψψ : gdot d.ψ d.ψ p = (k * x.e) ^ 2 * x.y * x.Gyc
  gbU : gdot d.β d.U p = x.e ^ 2 * (x.e * x.gbU0 + x.e ^ 2 * x.gbU1 + x.e ^ 3 * x.gbu)
  gaU : gdot d.α d.U p = x.e ^ 2 * (x.e * x.gaU0 + x.e ^ 2 * x.gaU1 + x.e ^ 3 * x.gau)
  gUU : gdot d.U d.U p = x.e ^ 2 * x.g00 + 2 * x.e ^ 3 * x.g01 + x.e ^ 4 * x.g11 + 2 * x.e ^ 4 * x.g0u + 2 * x.e ^ 5 * x.g1u + x.e ^ 6 * x.guu
  gab : gdot d.α d.β p = x.e ^ 4 * x.gab
  gcb : gdot d.χ d.β p = k * x.e * x.e ^ 2 * x.gcb
  yU : dy d.U p = x.e * x.yU0 + x.e ^ 2 * x.yU1 + x.e ^ 3 * x.yu
  yβ : dy d.β p = x.e ^ 2 * x.yb
  LU : Lap 3 d.U p = x.e * x.LU0 + x.e ^ 2 * x.LU1 + x.e ^ 3 * x.Lu
  Lα : Lap 5 d.α p = x.e ^ 2 * x.La
  Lβ : Lap 4 d.β p = x.e ^ 2 * x.Lb
  Lk : Lap 2 d.k p = x.e ^ 2 * x.Lk
  Lχ : Lap 5 d.χ p = k * x.e * x.Lc

theorem dv_of (h : SReg S e th uf Qf L1f p) (hp : 0 < p.1) (hx : IVal S e th uf Qf L1f p x) :
    DV (S.toData e) p x (Real.sqrt (3 * e / (4 * Real.pi))) (blim x).1 (blim x).2.1 (blim x).2.2.1 (blim x).2.2.2.2.1 (1 + e ^ 2 * x.bh) := by
  obtain ⟨c1, c2, c3, c4, c5⟩ := hx.c
  subst c1; subst c5
  obtain ⟨s1, s2, s3, s4, s5⟩ := h.sm
  obtain ⟨v1, v2, v3, v4, v5, v6, v7⟩ := hx.v
  obtain ⟨y1, y2, y3, y4⟩ := hx.y1
  have he := h.e0
  set k := Real.sqrt (3 * x.e / (4 * Real.pi)) with hk
  have hk0 : 0 < k := Real.sqrt_pos.2 (by positivity)
  have hk2 : k ^ 2 = 3 * x.e / (4 * Real.pi) := Real.sq_sqrt (by positivity)
  have hc0 : Scaled.c0 x.e = k * x.e := rfl
  have hse : Real.sqrt (Scaled.epss x.e) = k * x.cs := by
    rw [Scaled.epss, ← c3, Real.sqrt_mul (by positivity), Real.sqrt_sq c2.le]
  have L := laws_val h hp hx
  simp only [hc0, hse] at L
  obtain ⟨L1, L2, L3, L4, L5, L6⟩ := L
  have hU0 : ContDiffAt ℝ 3 U0r p := by unfold U0r; fun_prop
  have hU1 : ContDiffAt ℝ 3 U1r p := by unfold U1r; fun_prop
  have eU : (S.toData x.e).U =ᶠ[𝓝 p] fun q => x.e * U0r q + x.e ^ 2 * U1r q + x.e ^ 3 * uf q := by
    filter_upwards [h.hu] with q hq
    show x.e * (q.1 + q.2 ^ 2 - 3) / 2 + x.e ^ 2 * S.u2 q = _
    rw [hq, U0r]; ring
  obtain ⟨u1, u2, u3⟩ := congr_all eU
  obtain ⟨u4, u5, u6⟩ := lin3 x.e (x.e ^ 2) (x.e ^ 3) hU0 hU1 s1
  obtain ⟨a1, a2, a3⟩ := smul_all (x.e ^ 2) s2
  obtain ⟨b1, b2, b3⟩ := smul_all (x.e ^ 2) s3
  obtain ⟨-, -, k3⟩ := smul_all (x.e ^ 2) s4
  obtain ⟨g1, g2, g3⟩ := smul_all (k * x.e) s5
  have dU : (S.toData x.e).U p = x.e * x.upv := by
    rw [eU.eq_of_nhds, IA.upv, v1, v2, v3]; ring
  have dF : (S.toData x.e).F p = (blim x).2.2.1 := by
    show Real.exp (2 * (S.toData x.e).U p) = Real.exp (2 * x.e * x.upv)
    rw [dU]; ring_nf
  have hsm := (abs_lt.1 h.small).1
  constructor
  · rw [hk2]; field_simp
  · exact hk0
  · exact he
  · rw [c4]; exact hp
  · exact Real.exp_pos _
  · rw [v4]; linarith
  · exact c2
  · exact c3
  · exact c4.symm
  · rfl
  · exact dF
  · show Real.exp (2 * (x.e ^ 2 * S.kh p) - 2 * (S.toData x.e).U p) = Real.exp (2 * x.e ^ 2 * x.kh) / Real.exp (2 * x.e * x.upv)
    rw [dU, v5, ← Real.exp_sub]; ring_nf
  · show 1 + x.e ^ 2 * S.bh p = _; rw [v4]
  · show p.1 * (1 + x.e ^ 2 * S.bh p) ^ 2 = _; rw [v4, c4]
  · show Scaled.epss x.e = _; rw [Scaled.epss, hk2, c3]
  · show p.1 * (x.e ^ 2 * S.α p) = _; rw [v6, c4]
  · show x.e ^ 2 * S.α p = _; rw [v6]
  · show k * x.e * S.χ p = _; rw [v7]
  · exact L1
  · rw [c4]; exact L2
  · exact L3
  · exact L4
  · rw [c4]; exact L5
  · rw [c4]; exact L6
  · rw [hx.gy.1, c4, show x.e ^ 4 = (x.e ^ 2) ^ 2 by ring]; exact gdot_y (s2.differentiableAt (by simp)) _
  · rw [hx.gy.2, c4]; exact gdot_y (s5.differentiableAt (by simp)) _
  · obtain ⟨w1, w2, w3, -⟩ := hx.gb
    rw [w1, w2, w3, gdot, u1, u2, u4, u5]
    show 4 * p.1 * dy (fun q => x.e ^ 2 * S.bh q) p * _ + dz (fun q => x.e ^ 2 * S.bh q) p * _ = _
    rw [b1, b2]; simp only [gdot]; ring
  · obtain ⟨w1, w2, w3, -⟩ := hx.ga
    rw [w1, w2, w3, gdot, u1, u2, u4, u5]
    show 4 * p.1 * dy (fun q => x.e ^ 2 * S.α q) p * _ + dz (fun q => x.e ^ 2 * S.α q) p * _ = _
    rw [a1, a2]; simp only [gdot]; ring
  · obtain ⟨w1, w2, w3, w4, w5, w6⟩ := hx.gU
    rw [w1, w2, w3, w4, w5, w6, gdot, u1, u2, u4, u5]
    simp only [gdot]; ring
  · obtain ⟨-, -, -, w4⟩ := hx.ga
    rw [w4]
    show 4 * p.1 * dy (fun q => x.e ^ 2 * S.α q) p * dy (fun q => x.e ^ 2 * S.bh q) p +
      dz (fun q => x.e ^ 2 * S.α q) p * dz (fun q => x.e ^ 2 * S.bh q) p = _
    rw [a1, a2, b1, b2]; simp only [gdot]; ring
  · obtain ⟨-, -, -, w4⟩ := hx.gb
    rw [w4]
    show 4 * p.1 * dy (fun q => k * x.e * S.χ q) p * dy (fun q => x.e ^ 2 * S.bh q) p +
      dz (fun q => k * x.e * S.χ q) p * dz (fun q => x.e ^ 2 * S.bh q) p = _
    rw [g1, g2, b1, b2]; simp only [gdot]; ring
  · rw [u1, u4, y1, y2, y3]
  · rw [y4]; exact b1
  · obtain ⟨w1, w2, w3, -⟩ := hx.la; rw [u3, u6, w1, w2, w3]
  · rw [hx.la.2.2.2.2.2.1]; exact a3 5
  · rw [hx.la.2.2.2.1]; exact b3 4
  · rw [hx.la.2.2.2.2.1]; exact k3 2
  · rw [hx.la.2.2.2.2.2.2]; exact g3 5

/-! ## The rows as functions of the blocks -/

section G

variable (x : IA ℝ) (v : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ)

def gS : ℝ := 3 * x.e * (1 - 16 / 5 * x.e) * v.2.2.2.2.1 * (2 * v.1 ^ 2 * v.2.2.2.1 ^ 2 - v.2.2.2.1
  - 24 * x.e ^ 3 * (x.y * x.ch ^ 2) * v.2.1 ^ 2 * v.2.2.2.1 ^ 2 * v.2.2.2.2.2 ^ 2)
def gA1 : ℝ := x.ch * x.L1 - x.e * (x.cs * x.al) * v.1
def gA2 : ℝ := x.ch * x.I2 - x.e * (x.cs * x.al) * v.2.1
def g5 : ℝ := x.e * x.LU0 + x.e ^ 2 * x.LU1 + x.e ^ 3 * x.Lu + x.e ^ 2 * (x.e * x.gbU0 + x.e ^ 2 * x.gbU1 + x.e ^ 3 * x.gbu) * v.2.2.2.2.2
  + 1 / 2 * x.e ^ 4 * v.2.2.1 ^ 2 * x.Gya * v.2.2.2.2.2 ^ 2 - gS x v
def g4 : ℝ := 2 * x.e ^ 2 * x.Lk - 2 * gS x v + 1 / 2 * x.e ^ 4 * v.2.2.1 ^ 2 * x.Gya * v.2.2.2.2.2 ^ 2
  + 2 * x.e ^ 2 * (x.g00 + 2 * x.e * x.g01 + x.e ^ 2 * x.g11 + 2 * x.e ^ 2 * x.g0u + 2 * x.e ^ 3 * x.g1u + x.e ^ 4 * x.guu)
  + 6 * x.e ^ 3 * x.Gyc * v.2.2.2.2.2 ^ 2 + 6 * x.e * (1 - 16 / 5 * x.e) * v.2.2.2.2.1 * v.1 ^ 2 * v.2.2.2.1 ^ 2
  - 6 * x.e ^ 3 * v.2.2.2.2.1 * x.y * gA1 x v ^ 2 * v.2.2.2.2.2 ^ 2
  - 216 * x.e ^ 4 * (1 - 16 / 5 * x.e) * v.2.2.2.2.1 * (x.y * x.ch ^ 2) * v.2.1 ^ 2 * v.2.2.2.1 ^ 2 * v.2.2.2.2.2 ^ 2
  + 216 * x.e ^ 6 * v.2.2.2.2.1 * (x.y ^ 2 * x.ch ^ 2) * gA2 x v ^ 2 * v.2.2.2.2.2 ^ 4
def g3 : ℝ := x.e ^ 2 * x.Lb + (1 + x.e ^ 2 * x.bh) * v.2.2.2.2.1 * (-6 * x.e * (1 - 16 / 5 * x.e) * v.1 ^ 2 * v.2.2.2.1 ^ 2
  + 6 * x.e ^ 3 * x.y * gA1 x v ^ 2 * v.2.2.2.2.2 ^ 2)
  + 6 * x.e * (1 - 16 / 5 * x.e) * (1 + x.e ^ 2 * x.bh) * v.2.2.2.2.1 * v.2.2.2.1
  + 72 * x.e ^ 4 * (1 - 16 / 5 * x.e) * v.2.2.2.2.1 * (x.y * x.ch ^ 2) * v.2.1 ^ 2 * v.2.2.2.1 ^ 2 * v.2.2.2.2.2
  - 72 * x.e ^ 6 * v.2.2.2.2.1 * (x.y ^ 2 * x.ch ^ 2) * gA2 x v ^ 2 * v.2.2.2.2.2 ^ 3
def g2 : ℝ := x.La + 4 * x.e * (x.gaU0 + x.e * x.gaU1 + x.e ^ 2 * x.gau) - x.e ^ 2 * x.gab * v.2.2.2.2.2
  + 4 * x.al * (4 * x.e * (x.yU0 + x.e * x.yU1 + x.e ^ 2 * x.yu) - x.e ^ 2 * x.yb * v.2.2.2.2.2)
  + v.2.2.2.2.1 * v.2.2.2.1 ^ 2 * (-12 * (x.cs * x.ch * x.L1) * v.1 + 12 * x.e * (1 - 16 / 5 * x.e) * v.1 ^ 2 * x.al
    + 144 * x.e ^ 3 * (x.cs * x.y * x.ch ^ 2) * v.2.1 * gA2 x v * v.2.2.2.2.2 ^ 2)
def g1 : ℝ := x.Lc - x.e ^ 2 * x.gcb * v.2.2.2.2.2 - 4 * x.e ^ 2 * (x.ch * x.yb) * v.2.2.2.2.2
  + v.2.2.2.2.1 * (-(1 + x.e ^ 2 * x.bh) ^ 2 * (1 - 16 / 5 * x.e) * v.1 * x.Qp * v.2.2.2.1 ^ 2
    + gA1 x v * (x.Lp - x.e ^ 3 * (x.cs * x.y * x.al * x.Qp))
    + 12 * x.e * (1 - 16 / 5 * x.e) * v.1 * x.ch * v.2.1 * v.2.2.2.1 ^ 2 - 12 * x.e ^ 3 * (x.y * x.ch) * gA1 x v * gA2 x v * v.2.2.2.2.2 ^ 2)

end G

private theorem ev_low {x : IA ℝ} (K : ℕ) : ((x.q K).eval 0 = 1 ∧ (derivative (x.q K)).eval 0 = -1) ∧
    ((x.Fi K).eval 0 = 1 ∧ (derivative (x.Fi K)).eval 0 = -2 * x.U0) ∧ ((x.k2 K).eval 0 = 1 ∧ (derivative (x.k2 K)).eval 0 = 0) ∧
    (x.D.eval 0 = 1) ∧ (IA.sg (B := ℝ)).eval 0 = 1 ∧ (derivative (IA.sg (B := ℝ))).eval 0 = -16 / 5 := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · simp [IA.q, IA.q0, xp]
  · simp [IA.q, IA.q0, xp, derivative_pow]
  · simp [IA.Fi, xp]
  · simp [IA.Fi, xp, IA.up, derivative_pow]
  · simp [IA.k2, xp]
  · simp [IA.k2, xp, derivative_pow]
  · simp [IA.D]
  · simp [IA.sg]
  · simp [IA.sg]; norm_num

private theorem low3 (x : IA ℝ) (K : ℕ) : ∀ j < 2, (x.P3 K).coeff j = 0 := by
  obtain ⟨⟨a1, -⟩, ⟨b1, -⟩, ⟨c1, -⟩, d1, e1, -⟩ := ev_low (x := x) K
  have e : x.P3 K = X * (6 * (IA.sg * x.D * x.k2 K * x.Fi K - x.D * x.k2 K * IA.sg * x.q K ^ 2 * x.Fi K ^ 2)) +
      X ^ 2 * (C x.Lb + x.D * x.k2 K * (6 * X * C x.y * x.A1 K ^ 2 * x.Di K ^ 2)
        + 72 * X ^ 2 * IA.sg * x.k2 K * C (x.y * x.ch ^ 2) * x.I1 K ^ 2 * x.Fi K ^ 2 * x.Di K
        - 72 * X ^ 4 * x.k2 K * C (x.y ^ 2 * x.ch ^ 2) * x.A2 K ^ 2 * x.Di K ^ 3) := by
    rw [IA.P3]; ring
  intro j hj
  rw [e, coeff_add, coeff_X_pow_mul', if_neg (by omega), add_zero]
  rcases j with _ | j
  · simp
  · obtain rfl : j = 0 := by omega
    rw [coeff_X_mul, coeff_zero_eq_eval_zero]
    simp [a1, b1, c1, d1, e1]
private theorem low4 (x : IA ℝ) (K : ℕ) : ∀ j < 2, (x.P4 K).coeff j = 0 := by
  obtain ⟨⟨a1, -⟩, ⟨b1, -⟩, ⟨c1, -⟩, d1, e1, -⟩ := ev_low (x := x) K
  have e : x.P4 K = X * (6 * IA.sg * x.k2 K * (x.q K ^ 2 * x.Fi K ^ 2 - (2 * x.q K ^ 2 * x.Fi K ^ 2 - x.Fi K))) +
      X ^ 2 * (2 * C x.Lk + 144 * X ^ 2 * IA.sg * x.k2 K * C (x.y * x.ch ^ 2) * x.I1 K ^ 2 * x.Fi K ^ 2 * x.Di K ^ 2
        + C (algebraMap ℝ ℝ (1 / 2)) * X ^ 2 * x.F K ^ 2 * C x.Gya * x.Di K ^ 2
        + 2 * (C x.g00 + 2 * X * C x.g01 + X ^ 2 * C x.g11 + 2 * X ^ 2 * C x.g0u + 2 * X ^ 3 * C x.g1u + X ^ 4 * C x.guu)
        + 6 * X * C x.Gyc * x.Di K ^ 2 - 6 * X * x.k2 K * C x.y * x.A1 K ^ 2 * x.Di K ^ 2
        - 216 * X ^ 2 * IA.sg * x.k2 K * C (x.y * x.ch ^ 2) * x.I1 K ^ 2 * x.Fi K ^ 2 * x.Di K ^ 2
        + 216 * X ^ 4 * x.k2 K * C (x.y ^ 2 * x.ch ^ 2) * x.A2 K ^ 2 * x.Di K ^ 4) := by
    rw [IA.P4, IA.St]; ring
  intro j hj
  rw [e, coeff_add, coeff_X_pow_mul', if_neg (by omega), add_zero]
  rcases j with _ | j
  · simp
  · obtain rfl : j = 0 := by omega
    rw [coeff_X_mul, coeff_zero_eq_eval_zero]
    simp [a1, b1, c1, e1]
    norm_num
private theorem low5 (x : IA ℝ) (hU0 : x.LU0 = 3) (hU1 : x.LU1 = -108 / 5 - 18 * x.U0) (K : ℕ) : ∀ j < 3, (x.P5 K).coeff j = 0 := by
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩, -, e1, e2⟩ := ev_low (x := x) K
  set T : ℝ[X] := IA.sg * x.k2 K * (2 * x.q K ^ 2 * x.Fi K ^ 2 - x.Fi K) with hT
  have e : x.P5 K = X * (C x.LU0 - 3 * T) + X ^ 2 * C x.LU1 + X ^ 3 * (C x.Lu + (C x.gbU0 + X * C x.gbU1 + X ^ 2 * C x.gbu) * x.Di K
      + C (algebraMap ℝ ℝ (1 / 2)) * X * x.F K ^ 2 * C x.Gya * x.Di K ^ 2
      + 72 * X * IA.sg * x.k2 K * C (x.y * x.ch ^ 2) * x.I1 K ^ 2 * x.Fi K ^ 2 * x.Di K ^ 2) := by
    rw [IA.P5, IA.St, hT]; ring
  have t0 : T.coeff 0 = 1 := by rw [coeff_zero_eq_eval_zero]; simp [hT, a1, b1, c1, e1]; norm_num
  have t1 : T.coeff 1 = -36 / 5 - 6 * x.U0 := by
    have : T.coeff 1 = (derivative T).eval 0 := by rw [← coeff_zero_eq_eval_zero, coeff_derivative]; simp
    rw [this, hT]
    simp only [derivative_mul, derivative_sub, derivative_pow, derivative_ofNat, eval_add, eval_sub, eval_mul, eval_pow, eval_ofNat, eval_zero,
      a1, a2, b1, b2, c1, c2, e1, e2, eval_C, eval_natCast, map_natCast]
    norm_num; ring
  have c3 : ∀ j, (3 * T).coeff j = 3 * T.coeff j := fun j => by
    rw [show (3 : ℝ[X]) = C 3 from rfl, coeff_C_mul]
  have f1 : (X * (C x.LU0 - 3 * T)).coeff 1 = (C x.LU0 - 3 * T).coeff 0 := coeff_X_mul _ 0
  have f2 : (X * (C x.LU0 - 3 * T)).coeff 2 = (C x.LU0 - 3 * T).coeff 1 := coeff_X_mul _ 1
  intro j hj
  rw [e, coeff_add, coeff_X_pow_mul' _ 3, if_neg (by omega), add_zero, coeff_add]
  rcases j with _ | _ | j
  · simp
  · rw [zero_add, f1, coeff_X_pow_mul', if_neg (by norm_num), coeff_sub, c3, t0, coeff_C_zero, hU0]; norm_num
  · obtain rfl : j = 0 := by omega
    rw [show 0 + 1 + 1 = 2 from rfl, f2, coeff_X_pow_mul', if_pos (by norm_num), coeff_sub, c3, t1]
    simp [coeff_C, hU1]; ring

private theorem row_lim (k : ℕ) {x : IA ℝ} {P : ℕ → ℝ[X]} {g : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ} (hg : Continuous g)
    (hP : ∀ K, (P K).eval x.e = g (bl x K)) (low : ∀ K, ∀ j < k, (P K).coeff j = 0) (h0 : Tendsto (fun K => dval k (P K) x.e) atTop (𝓝 0))
    (hl : Tendsto (bl x) atTop (𝓝 (blim x))) : g (blim x) = 0 := by
  have h1 : Tendsto (fun K => g (bl x K)) atTop (𝓝 (g (blim x))) := (hg.tendsto _).comp hl
  have h2 : Tendsto (fun K => g (bl x K)) atTop (𝓝 0) := by
    have := h0.const_mul (x.e ^ k)
    rw [mul_zero] at this
    exact this.congr fun K => by rw [← hP, dval_eq k _ _ (low K)]
  exact tendsto_nhds_unique h1 h2

section alg

variable {d : Data} {k q I1 Fv k2 Dv : ℝ}

private theorem sgD (D : DV d p x k q I1 Fv k2 Dv) : 1 - 16 / 5 * x.e = x.cs ^ 2 := by rw [D.cs]; ring
private theorem alg_U (D : DV d p x k q I1 Fv k2 Dv) (hG : g5 x (q, I1, Fv, 1 / Fv, k2, 1 / Dv) = 0) :
    Lap 3 d.U p + gdot d.β d.U p / d.R p + d.F p ^ 2 * gdot d.om d.om p / (2 * d.Ysq p) - d.m p / d.F p * d.Stt p = 0 := by
  have hs := sgD D
  obtain ⟨k0, e0, y0, F0, D0⟩ := And.intro D.k0.ne' (And.intro D.e0.ne' (And.intro D.y0.ne' (And.intro D.F0.ne' D.D0.ne')))
  refine Eq.trans (b := 1 * g5 x (q, I1, Fv, 1 / Fv, k2, 1 / Dv)) ?_ (by rw [hG, mul_zero])
  simp only [g5, gS, gA1, gA2, ← D.dD, hs, Data.Stt, Data.ww, Data.wW, Data.WW, Data.ww', Data.v, Data.v1, Data.V, D.F, D.m, D.R, D.Y, D.eps, D.om,
    D.al, D.chi, D.wt, D.wp, D.wt1, D.wp1, D.Wt, D.Wp, D.goo, D.gψψ, D.gbU, D.gaU, D.gUU, D.gab, D.gcb, D.yU, D.yβ, D.LU, D.Lα, D.Lβ, D.Lk, D.Lχ, D.y]
  rw [D.kπ]
  field_simp
  ring
private theorem alg_k (D : DV d p x k q I1 Fv k2 Dv) (hG : g4 x (q, I1, Fv, 1 / Fv, k2, 1 / Dv) = 0) :
    2 * Lap 2 d.k p - 2 * d.m p / d.F p * d.Stt p + d.F p ^ 2 * gdot d.om d.om p / (2 * d.Ysq p) + 2 * gdot d.U d.U p
      + 8 * Real.pi * gdot d.ψ d.ψ p / d.Ysq p - 8 * Real.pi * d.m p * d.ww p + 384 * Real.pi ^ 2 * d.m p * d.WW p / d.Ysq p = 0 := by
  have hs := sgD D
  obtain ⟨k0, e0, y0, F0, D0⟩ := And.intro D.k0.ne' (And.intro D.e0.ne' (And.intro D.y0.ne' (And.intro D.F0.ne' D.D0.ne')))
  refine Eq.trans (b := 1 * g4 x (q, I1, Fv, 1 / Fv, k2, 1 / Dv)) ?_ (by rw [hG, mul_zero])
  simp only [g4, gS, gA1, gA2, ← D.dD, hs, Data.Stt, Data.ww, Data.wW, Data.WW, Data.ww', Data.v, Data.v1, Data.V, D.F, D.m, D.R, D.Y, D.eps, D.om,
    D.al, D.chi, D.wt, D.wp, D.wt1, D.wp1, D.Wt, D.Wp, D.goo, D.gψψ, D.gbU, D.gaU, D.gUU, D.gab, D.gcb, D.yU, D.yβ, D.LU, D.Lα, D.Lβ, D.Lk, D.Lχ, D.y]
  rw [D.kπ]
  field_simp
  ring
private theorem alg_Y (D : DV d p x k q I1 Fv k2 Dv) (hG : g3 x (q, I1, Fv, 1 / Fv, k2, 1 / Dv) = 0) :
    Lap 4 d.β p + 8 * Real.pi * d.m p * d.R p * (d.ww p + d.eps) - 128 * Real.pi ^ 2 * d.m p * d.WW p / (p.1 * d.R p) = 0 := by
  have hs := sgD D
  obtain ⟨k0, e0, y0, F0, D0⟩ := And.intro D.k0.ne' (And.intro D.e0.ne' (And.intro D.y0.ne' (And.intro D.F0.ne' D.D0.ne')))
  refine Eq.trans (b := 1 * g3 x (q, I1, Fv, 1 / Fv, k2, 1 / Dv)) ?_ (by rw [hG, mul_zero])
  simp only [g3, gS, gA1, gA2, ← D.dD, hs, Data.Stt, Data.ww, Data.wW, Data.WW, Data.ww', Data.v, Data.v1, Data.V, D.F, D.m, D.R, D.Y, D.eps, D.om,
    D.al, D.chi, D.wt, D.wp, D.wt1, D.wp1, D.Wt, D.Wp, D.goo, D.gψψ, D.gbU, D.gaU, D.gUU, D.gab, D.gcb, D.yU, D.yβ, D.LU, D.Lα, D.Lβ, D.Lk, D.Lχ, D.y]
  rw [D.kπ]
  field_simp
  ring
private theorem alg_ω (D : DV d p x k q I1 Fv k2 Dv) (hG : g2 x (q, I1, Fv, 1 / Fv, k2, 1 / Dv) = 0) :
    Lap 5 d.α p + 4 * gdot d.α d.U p - gdot d.α d.β p / d.R p + 4 * d.α p * (4 * dy d.U p - dy d.β p / d.R p)
      + 16 * Real.pi * d.m p / (d.F p * p.1) * (d.wt p * d.v p - 16 * Real.pi * d.Wt (d.ψ p) * d.V p / d.Ysq p) = 0 := by
  have hs := sgD D
  obtain ⟨k0, e0, y0, F0, D0⟩ := And.intro D.k0.ne' (And.intro D.e0.ne' (And.intro D.y0.ne' (And.intro D.F0.ne' D.D0.ne')))
  refine Eq.trans (b := x.e ^ 2 * g2 x (q, I1, Fv, 1 / Fv, k2, 1 / Dv)) ?_ (by rw [hG, mul_zero])
  simp only [g2, gS, gA1, gA2, ← D.dD, hs, Data.Stt, Data.ww, Data.wW, Data.WW, Data.ww', Data.v, Data.v1, Data.V, D.F, D.m, D.R, D.Y, D.eps, D.om,
    D.al, D.chi, D.wt, D.wp, D.wt1, D.wp1, D.Wt, D.Wp, D.goo, D.gψψ, D.gbU, D.gaU, D.gUU, D.gab, D.gcb, D.yU, D.yβ, D.LU, D.Lα, D.Lβ, D.Lk, D.Lχ, D.y]
  rw [D.kπ]
  field_simp
  ring
private theorem alg_ψ (D : DV d p x k q I1 Fv k2 Dv) (hG : g1 x (q, I1, Fv, 1 / Fv, k2, 1 / Dv) = 0) :
    Lap 5 d.χ p - gdot d.χ d.β p / d.R p - 4 * d.χ p * dy d.β p / d.R p
      + d.m p * d.R p ^ 2 * d.ww' p - 16 * Real.pi * d.m p * d.wW p / p.1 = 0 := by
  have hs := sgD D
  obtain ⟨k0, e0, y0, F0, D0⟩ := And.intro D.k0.ne' (And.intro D.e0.ne' (And.intro D.y0.ne' (And.intro D.F0.ne' D.D0.ne')))
  refine Eq.trans (b := k * x.e * g1 x (q, I1, Fv, 1 / Fv, k2, 1 / Dv)) ?_ (by rw [hG, mul_zero])
  simp only [g1, gS, gA1, gA2, ← D.dD, hs, Data.Stt, Data.ww, Data.wW, Data.WW, Data.ww', Data.v, Data.v1, Data.V, D.F, D.m, D.R, D.Y, D.eps, D.om,
    D.al, D.chi, D.wt, D.wp, D.wt1, D.wp1, D.Wt, D.Wp, D.goo, D.gψψ, D.gbU, D.gaU, D.gUU, D.gab, D.gcb, D.yU, D.yβ, D.LU, D.Lα, D.Lβ, D.Lk, D.Lχ, D.y]
  rw [D.kπ]
  field_simp
  ring

end alg

private theorem std_U (hx : IVal S e th uf Qf L1f p x) : x.LU0 = 3 ∧ x.LU1 = -108 / 5 - 18 * x.U0 := by
  have r1 : ∀ q : Pt, HasFDerivAt (fun q : Pt => q.1 + q.2 ^ 2) (ContinuousLinearMap.fst ℝ ℝ ℝ + (2 * q.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) q := fun q => by
    have := (hasFDerivAt_fst (𝕜 := ℝ) (p := q)).add ((hasFDerivAt_snd (𝕜 := ℝ) (p := q)).pow 2)
    refine this.congr_fderiv ?_
    ext <;> simp
  have poly : ∀ a b c : ℝ, ∀ q : Pt, Lap 3 (fun q : Pt => a * (q.1 + q.2 ^ 2) ^ 2 + b * (q.1 + q.2 ^ 2) + c) q = 20 * a * (q.1 + q.2 ^ 2) + 6 * b := by
    intro a b c
    have h1 : ∀ q : Pt, HasFDerivAt (fun q : Pt => a * (q.1 + q.2 ^ 2) ^ 2 + b * (q.1 + q.2 ^ 2) + c)
        ((2 * a * (q.1 + q.2 ^ 2) + b) • (ContinuousLinearMap.fst ℝ ℝ ℝ + (2 * q.2) • ContinuousLinearMap.snd ℝ ℝ ℝ)) q := fun q => by
      refine ((((r1 q).pow 2).const_mul a).add ((r1 q).const_mul b)).add_const c |>.congr_fderiv ?_
      ext <;> simp <;> ring
    have d1 : dy (fun q : Pt => a * (q.1 + q.2 ^ 2) ^ 2 + b * (q.1 + q.2 ^ 2) + c) = fun q => 2 * a * (q.1 + q.2 ^ 2) + b := by
      ext q; rw [dy, (h1 q).fderiv]; simp
    have d2 : dz (fun q : Pt => a * (q.1 + q.2 ^ 2) ^ 2 + b * (q.1 + q.2 ^ 2) + c) = fun q => (2 * a * (q.1 + q.2 ^ 2) + b) * (2 * q.2) := by
      ext q; rw [dz, (h1 q).fderiv]; simp
    have d3 : ∀ q : Pt, dy (fun q : Pt => 2 * a * (q.1 + q.2 ^ 2) + b) q = 2 * a := fun q => by
      rw [dy, (((r1 q).const_mul (2 * a)).add_const b).fderiv]; simp
    have d4 : ∀ q : Pt, dz (fun q : Pt => (2 * a * (q.1 + q.2 ^ 2) + b) * (2 * q.2)) q = 2 * a * (2 * q.2) * (2 * q.2) + (2 * a * (q.1 + q.2 ^ 2) + b) * 2 := fun q => by
      have h2 : HasFDerivAt (fun q : Pt => (2 * a * (q.1 + q.2 ^ 2) + b) * (2 * q.2)) _ q :=
        (((r1 q).const_mul (2 * a)).add_const b).mul ((hasFDerivAt_snd (𝕜 := ℝ) (p := q)).const_mul 2)
      rw [dz, h2.fderiv]; simp; ring
    intro q
    rw [Lap, d2, d4, d1, d3]; ring
  obtain ⟨w1, w2, -⟩ := hx.la
  have e0 : U0r = fun q : Pt => 0 * (q.1 + q.2 ^ 2) ^ 2 + 1 / 2 * (q.1 + q.2 ^ 2) + -3 / 2 := by ext q; rw [U0r]; ring
  have e1 : U1r = fun q : Pt => -9 / 20 * (q.1 + q.2 ^ 2) ^ 2 + 9 / 10 * (q.1 + q.2 ^ 2) + -9 / 20 := by ext q; rw [U1r]; ring
  constructor
  · rw [w1, e0, poly]; norm_num
  · rw [w2, e1, poly, hx.v.1, U0r]; ring
private theorem blim_eq (hx : IVal S e th uf Qf L1f p x) : blim x =
    ((blim x).1, (blim x).2.1, (blim x).2.2.1, 1 / (blim x).2.2.1, (blim x).2.2.2.2.1, 1 / (1 + e ^ 2 * x.bh)) := by
  have h1 : (blim x).2.2.2.1 = 1 / (blim x).2.2.1 := by
    show Real.exp (-2 * x.e * x.upv) = 1 / Real.exp (2 * x.e * x.upv)
    rw [one_div, ← Real.exp_neg]; ring_nf
  rw [← h1, ← hx.c.1]; rfl
private theorem hlim (h : SReg S e th uf Qf L1f p) (hx : IVal S e th uf Qf L1f p x) : Tendsto (bl x) atTop (𝓝 (blim x)) :=
  bl_lim x (by rw [hx.c.1, hx.v.2.2.2.1]; exact h.small)

/-- The five rows. Order of the rows: `ψ, ω, Y, k, U`. -/
theorem row_ψ (h : SReg S e th uf Qf L1f p) (hp : 0 < p.1) (hx : IVal S e th uf Qf L1f p x)
    (h0 : Tendsto (fun K => x.rows K 0) atTop (𝓝 0)) : let d := S.toData e
    Lap 5 d.χ p - gdot d.χ d.β p / d.R p - 4 * d.χ p * dy d.β p / d.R p
      + d.m p * d.R p ^ 2 * d.ww' p - 16 * Real.pi * d.m p * d.wW p / p.1 = 0 := by
  intro d
  have h1 := row_lim 0 (x := x) (P := x.P1) (g := g1 x) (by
    show Continuous fun v => g1 x v
    simp only [g1, gS, gA1, gA2]
    fun_prop) (fun K => by
    simp only [IA.P1, IA.St, IA.sg, IA.D, IA.A1, IA.A2, eval_add, eval_sub, eval_neg, eval_mul, eval_pow, eval_X, eval_C, eval_one, eval_ofNat, Algebra.algebraMap_self, RingHom.id_apply, g1, gS, gA1, gA2, bl]) (fun _ j hj => absurd hj (by omega)) h0 (hlim h hx)
  rw [blim_eq hx] at h1
  exact alg_ψ (dv_of h hp hx) h1
theorem row_ω (h : SReg S e th uf Qf L1f p) (hp : 0 < p.1) (hx : IVal S e th uf Qf L1f p x)
    (h0 : Tendsto (fun K => x.rows K 1) atTop (𝓝 0)) : let d := S.toData e
    Lap 5 d.α p + 4 * gdot d.α d.U p - gdot d.α d.β p / d.R p + 4 * d.α p * (4 * dy d.U p - dy d.β p / d.R p)
      + 16 * Real.pi * d.m p / (d.F p * p.1) * (d.wt p * d.v p - 16 * Real.pi * d.Wt (d.ψ p) * d.V p / d.Ysq p) = 0 := by
  intro d
  have h1 := row_lim 0 (x := x) (P := x.P2) (g := g2 x) (by
    show Continuous fun v => g2 x v
    simp only [g2, gS, gA1, gA2]
    fun_prop) (fun K => by
    simp only [IA.P2, IA.St, IA.sg, IA.D, IA.A1, IA.A2, eval_add, eval_sub, eval_neg, eval_mul, eval_pow, eval_X, eval_C, eval_one, eval_ofNat, Algebra.algebraMap_self, RingHom.id_apply, g2, gS, gA1, gA2, bl]) (fun _ j hj => absurd hj (by omega)) h0 (hlim h hx)
  rw [blim_eq hx] at h1
  exact alg_ω (dv_of h hp hx) h1
theorem row_Y (h : SReg S e th uf Qf L1f p) (hp : 0 < p.1) (hx : IVal S e th uf Qf L1f p x)
    (h0 : Tendsto (fun K => x.rows K 2) atTop (𝓝 0)) : let d := S.toData e
    Lap 4 d.β p + 8 * Real.pi * d.m p * d.R p * (d.ww p + d.eps) - 128 * Real.pi ^ 2 * d.m p * d.WW p / (p.1 * d.R p) = 0 := by
  intro d
  have h1 := row_lim 2 (x := x) (P := x.P3) (g := g3 x) (by
    show Continuous fun v => g3 x v
    simp only [g3, gS, gA1, gA2]
    fun_prop) (fun K => by
    simp only [IA.P3, IA.St, IA.sg, IA.D, IA.A1, IA.A2, eval_add, eval_sub, eval_neg, eval_mul, eval_pow, eval_X, eval_C, eval_one, eval_ofNat, Algebra.algebraMap_self, RingHom.id_apply, g3, gS, gA1, gA2, bl]) (low3 x) h0 (hlim h hx)
  rw [blim_eq hx] at h1
  exact alg_Y (dv_of h hp hx) h1
theorem row_k (h : SReg S e th uf Qf L1f p) (hp : 0 < p.1) (hx : IVal S e th uf Qf L1f p x)
    (h0 : Tendsto (fun K => x.rows K 3) atTop (𝓝 0)) : let d := S.toData e
    2 * Lap 2 d.k p - 2 * d.m p / d.F p * d.Stt p + d.F p ^ 2 * gdot d.om d.om p / (2 * d.Ysq p) + 2 * gdot d.U d.U p
      + 8 * Real.pi * gdot d.ψ d.ψ p / d.Ysq p - 8 * Real.pi * d.m p * d.ww p + 384 * Real.pi ^ 2 * d.m p * d.WW p / d.Ysq p = 0 := by
  intro d
  have h1 := row_lim 2 (x := x) (P := x.P4) (g := g4 x) (by
    show Continuous fun v => g4 x v
    simp only [g4, gS, gA1, gA2]
    fun_prop) (fun K => by
    simp only [IA.P4, IA.St, IA.sg, IA.D, IA.A1, IA.A2, eval_add, eval_sub, eval_neg, eval_mul, eval_pow, eval_X, eval_C, eval_one, eval_ofNat, Algebra.algebraMap_self, RingHom.id_apply, g4, gS, gA1, gA2, bl]) (low4 x) h0 (hlim h hx)
  rw [blim_eq hx] at h1
  exact alg_k (dv_of h hp hx) h1
theorem row_U (h : SReg S e th uf Qf L1f p) (hp : 0 < p.1) (hx : IVal S e th uf Qf L1f p x)
    (h0 : Tendsto (fun K => x.rows K 4) atTop (𝓝 0)) : let d := S.toData e
    Lap 3 d.U p + gdot d.β d.U p / d.R p + d.F p ^ 2 * gdot d.om d.om p / (2 * d.Ysq p) - d.m p / d.F p * d.Stt p = 0 := by
  intro d
  have h1 := row_lim 3 (x := x) (P := x.P5) (g := g5 x) (by
    show Continuous fun v => g5 x v
    simp only [g5, gS, gA1, gA2]
    fun_prop) (fun K => by
    simp only [IA.P5, IA.St, IA.sg, IA.D, IA.A1, IA.A2, eval_add, eval_sub, eval_neg, eval_mul, eval_pow, eval_X, eval_C, eval_one, eval_ofNat, Algebra.algebraMap_self, RingHom.id_apply, g5, gS, gA1, gA2, bl]) (low5 x (std_U hx).1 (std_U hx).2) h0 (hlim h hx)
  rw [blim_eq hx] at h1
  exact alg_U (dv_of h hp hx) h1

end int

end

end ExA

end KerrPerfectFluid
