import KerrSource.Analysis.CoreStatement

/-! # The equations depend only on germs -/

open scoped ContDiff Topology

namespace KerrPerfectFluid

variable [Spin]

noncomputable section

namespace ExB

private theorem congr_dy {f g : Pt → ℝ} {p : Pt} (h : f =ᶠ[𝓝 p] g) : dy f =ᶠ[𝓝 p] dy g :=
  (h.fderiv (𝕜 := ℝ)).mono fun x hx => by simp only [dy, hx]
private theorem congr_dz {f g : Pt → ℝ} {p : Pt} (h : f =ᶠ[𝓝 p] g) : dz f =ᶠ[𝓝 p] dz g :=
  (h.fderiv (𝕜 := ℝ)).mono fun x hx => by simp only [dz, hx]
private theorem congr_lap (n : ℝ) {f g : Pt → ℝ} {p : Pt} (h : f =ᶠ[𝓝 p] g) : Lap n f p = Lap n g p := by
  simp only [Lap, (congr_dz (congr_dz h)).eq_of_nhds, (congr_dy (congr_dy h)).eq_of_nhds, (congr_dy h).eq_of_nhds]
private theorem congr_gdot {f g f' g' : Pt → ℝ} {p : Pt} (h : f =ᶠ[𝓝 p] g) (h' : f' =ᶠ[𝓝 p] g') :
    gdot f f' p = gdot g g' p := by
  simp only [gdot, (congr_dz h).eq_of_nhds, (congr_dy h).eq_of_nhds, (congr_dz h').eq_of_nhds, (congr_dy h').eq_of_nhds]
private theorem congr_rad {f g : Pt → ℝ} {p : Pt} (h : f =ᶠ[𝓝 p] g) : rad f p = rad g p := by
  simp only [rad, (congr_dz h).eq_of_nhds, (congr_dy h).eq_of_nhds]

private structure CongrAt (d d' : Data) (p : Pt) : Prop where
  eps : d'.eps = d.eps
  U : d'.U =ᶠ[𝓝 p] d.U
  α : d'.α =ᶠ[𝓝 p] d.α
  β : d'.β =ᶠ[𝓝 p] d.β
  k : d'.k =ᶠ[𝓝 p] d.k
  χ : d'.χ =ᶠ[𝓝 p] d.χ
  Wt : d'.Wt =ᶠ[𝓝 (d.ψ p)] d.Wt
  Wp : d'.Wp =ᶠ[𝓝 (d.ψ p)] d.Wp

namespace CongrAt

variable {d d' : Data} {p : Pt} (c : CongrAt d d' p)
include c

private theorem ψ : d'.ψ =ᶠ[𝓝 p] d.ψ := c.χ.mono fun x hx => by simp only [Data.ψ, hx]
private theorem om : d'.om =ᶠ[𝓝 p] d.om := c.α.mono fun x hx => by simp only [Data.om, hx]
private theorem F : d'.F =ᶠ[𝓝 p] d.F := c.U.mono fun x hx => by simp only [Data.F, hx]
private theorem R : d'.R =ᶠ[𝓝 p] d.R := c.β.mono fun x hx => by simp only [Data.R, hx]
private theorem m : d'.m p = d.m p := by simp only [Data.m, c.U.eq_of_nhds, c.k.eq_of_nhds]
private theorem Ysq : d'.Ysq p = d.Ysq p := by simp only [Data.Ysq, c.R.eq_of_nhds]
private theorem Wtψ : d'.Wt (d'.ψ p) = d.Wt (d.ψ p) := by rw [c.ψ.eq_of_nhds, c.Wt.eq_of_nhds]
private theorem Wpψ : d'.Wp (d'.ψ p) = d.Wp (d.ψ p) := by rw [c.ψ.eq_of_nhds, c.Wp.eq_of_nhds]
private theorem wt : d'.wt p = d.wt p := by simp only [Data.wt, c.ψ.eq_of_nhds, c.Wt.deriv_eq]
private theorem wp : d'.wp p = d.wp p := by simp only [Data.wp, c.ψ.eq_of_nhds, c.Wp.deriv_eq]
private theorem wt1 : d'.wt1 p = d.wt1 p := by simp only [Data.wt1, c.ψ.eq_of_nhds, c.Wt.deriv.deriv_eq]
private theorem wp1 : d'.wp1 p = d.wp1 p := by simp only [Data.wp1, c.ψ.eq_of_nhds, c.Wp.deriv.deriv_eq]
private theorem v : d'.v p = d.v p := by simp only [Data.v, c.wp, c.wt, c.om.eq_of_nhds]
private theorem v1 : d'.v1 p = d.v1 p := by simp only [Data.v1, c.wp1, c.wt1, c.om.eq_of_nhds]
private theorem V : d'.V p = d.V p := by simp only [Data.V, c.Wtψ, c.Wpψ, c.om.eq_of_nhds]
private theorem ww : d'.ww p = d.ww p := by simp only [Data.ww, c.wt, c.F.eq_of_nhds, c.v, c.Ysq]
private theorem wW : d'.wW p = d.wW p := by simp only [Data.wW, c.wt, c.F.eq_of_nhds, c.v, c.Ysq, c.Wtψ, c.V]
private theorem WW : d'.WW p = d.WW p := by simp only [Data.WW, c.F.eq_of_nhds, c.Ysq, c.Wtψ, c.V]
private theorem ww' : d'.ww' p = d.ww' p := by simp only [Data.ww', c.wt, c.wt1, c.F.eq_of_nhds, c.v, c.v1, c.Ysq]
private theorem Stt : d'.Stt p = d.Stt p := by simp only [Data.Stt, c.wt, c.eps, c.F.eq_of_nhds, c.Wtψ, c.Ysq]
private theorem twoP : d'.twoP p = d.twoP p := by
  simp only [Data.twoP, c.ww, congr_gdot c.ψ c.ψ, c.m, c.Ysq, c.eps]

end CongrAt

/-- The equations at a point see only the germs of the fields there and the germs of the laws at `ψ p`. -/
theorem rows_congr {d d' : Data} (hM : d'.M = d.M) (hA : d'.a = d.a) (he : d'.eps = d.eps)
    (hf : ∀ p ∈ ball, d'.U =ᶠ[𝓝 p] d.U ∧ d'.α =ᶠ[𝓝 p] d.α ∧ d'.β =ᶠ[𝓝 p] d.β ∧ d'.k =ᶠ[𝓝 p] d.k ∧ d'.χ =ᶠ[𝓝 p] d.χ)
    (hS : ∀ p : Pt, 0 ≤ p.1 → p.1 + p.2 ^ 2 = 1 → d'.P =ᶠ[𝓝 p] d.P ∧ d'.Q =ᶠ[𝓝 p] d.Q)
    (hW : ∀ p ∈ ball, d'.Wt =ᶠ[𝓝 (d.ψ p)] d.Wt ∧ d'.Wp =ᶠ[𝓝 (d.ψ p)] d.Wp) (h : Rows d) : Rows d' := by
  have key : ∀ p ∈ ball, CongrAt d d' p := fun p hp =>
    ⟨he, (hf p hp).1, (hf p hp).2.1, (hf p hp).2.2.1, (hf p hp).2.2.2.1, (hf p hp).2.2.2.2, (hW p hp).1, (hW p hp).2⟩
  have hFK : ∀ p : Pt, 0 ≤ p.1 → p.1 + p.2 ^ 2 = 1 → d'.FK =ᶠ[𝓝 p] d.FK := fun p h0 h1 => by
    filter_upwards [(hS p h0 h1).1, (hS p h0 h1).2] with x h2 h3
    simp only [Data.FK, Data.rho, Data.sK, Data.ka, h2, h3, hM, hA]
  have haK : ∀ p : Pt, 0 ≤ p.1 → p.1 + p.2 ^ 2 = 1 → d'.aK =ᶠ[𝓝 p] d.aK := fun p h0 h1 => by
    filter_upwards [(hS p h0 h1).1, (hS p h0 h1).2] with x h2 h3
    simp only [Data.aK, Data.rho, Data.sK, Data.ka, h2, h3, hM, hA]
  constructor
  · intro p h0 h1
    have c := key p ⟨h0.le, h1.le⟩
    simp only [congr_lap 3 c.U, congr_gdot c.β c.U, congr_gdot c.om c.om, c.R.eq_of_nhds, c.F.eq_of_nhds, c.Ysq, c.m, c.Stt]
    exact h.eqU p h0 h1
  · intro p h0 h1
    have c := key p ⟨h0.le, h1.le⟩
    simp only [congr_lap 5 c.α, congr_gdot c.α c.U, congr_gdot c.α c.β, c.R.eq_of_nhds, c.F.eq_of_nhds, c.Ysq, c.m,
      c.α.eq_of_nhds, (congr_dy c.U).eq_of_nhds, (congr_dy c.β).eq_of_nhds, c.wt, c.v, c.Wtψ, c.V]
    exact h.eqω p h0 h1
  · intro p h0 h1
    have c := key p ⟨h0.le, h1.le⟩
    simp only [congr_lap 4 c.β, c.R.eq_of_nhds, c.m, c.ww, c.WW, c.eps]
    exact h.eqY p h0 h1
  · intro p h0 h1
    have c := key p ⟨h0.le, h1.le⟩
    simp only [congr_lap 2 c.k, congr_gdot c.om c.om, congr_gdot c.U c.U, congr_gdot c.ψ c.ψ, c.F.eq_of_nhds, c.Ysq, c.m,
      c.Stt, c.ww, c.WW]
    exact h.eqk p h0 h1
  · intro p h0 h1
    have c := key p ⟨h0.le, h1.le⟩
    simp only [congr_lap 5 c.χ, congr_gdot c.χ c.β, c.χ.eq_of_nhds, (congr_dy c.β).eq_of_nhds, c.R.eq_of_nhds, c.m,
      c.ww', c.wW]
    exact h.eqψ p h0 h1
  · intro p h0 h1
    have c := key p ⟨h0, h1.le⟩
    rw [c.F.eq_of_nhds, (hFK p h0 h1).eq_of_nhds, congr_rad c.F, congr_rad (hFK p h0 h1)]
    exact h.bU p h0 h1
  · intro p h0 h1
    have c := key p ⟨h0, h1.le⟩
    rw [c.α.eq_of_nhds, (haK p h0 h1).eq_of_nhds, congr_rad c.α, congr_rad (haK p h0 h1)]
    exact h.bα p h0 h1
  · intro p h0 h1
    have c := key p ⟨h0, h1.le⟩
    rw [c.R.eq_of_nhds, (hS p h0 h1).2.eq_of_nhds, congr_rad c.R, congr_rad (hS p h0 h1).2]
    exact h.bβ p h0 h1
  · intro p h0 h1
    have c := key p ⟨h0, h1.le⟩
    have : d'.EK p = d.EK p := by
      simp only [Data.EK, Data.rho, Data.sK, Data.ka, hM, hA, (hS p h0 h1).1.eq_of_nhds, (hS p h0 h1).2.eq_of_nhds,
        (congr_dz (hS p h0 h1).1).eq_of_nhds, (congr_dz (hS p h0 h1).2).eq_of_nhds]
    rw [c.k.eq_of_nhds, this]
    exact h.bk p h0 h1
  · intro p h0 h1
    rw [(key p ⟨h0, h1.le⟩).χ.eq_of_nhds]
    exact h.bχ p h0 h1
  · intro p h0 h1
    rw [(key p ⟨h0.le, h1.le⟩).twoP]
    exact h.bp p h0 h1

/-- The primitives of the laws near `x` see the laws only between `0` and `x / c₀`. -/
theorem law_congr {e : ℝ} (he : 0 < e) {S S' : Scaled} (hτ : S'.τ = S.τ) {R : ℝ}
    (hL : ∀ x, |x| < R → S'.L x = S.L x) (hB : ∀ x, |x| < R → S'.B x = S.B x) {x : ℝ} (hx : |x| < Scaled.c0 e * R) :
    (S'.toData e).Wt =ᶠ[𝓝 x] (S.toData e).Wt ∧ (S'.toData e).Wp =ᶠ[𝓝 x] (S.toData e).Wp := by
  have hc : 0 < Scaled.c0 e := mul_pos (Real.sqrt_pos.2 (div_pos (by linarith) (by positivity))) he
  have hn : ∀ᶠ x' in 𝓝 x, |x'| < Scaled.c0 e * R := (isOpen_lt continuous_abs continuous_const).mem_nhds hx
  have hs : ∀ x', |x'| < Scaled.c0 e * R → ∀ s ∈ Set.uIcc 0 (x' / Scaled.c0 e), |s| < R := by
    intro x' h s hs
    have h1 := Set.abs_sub_left_of_mem_uIcc hs
    rw [sub_zero, sub_zero, abs_div, abs_of_pos hc] at h1
    exact h1.trans_lt ((div_lt_iff₀ hc).2 (by linarith))
  constructor
  · filter_upwards [hn] with x' h
    simp only [Scaled.toData]
    rw [intervalIntegral.integral_congr (g := fun s => Real.sqrt (S.q2 e s))]
    intro s h1
    simp only [Scaled.q2, hτ, hB s (hs x' h s h1)]
  · filter_upwards [hn] with x' h
    simp only [Scaled.toData]
    rw [intervalIntegral.integral_congr (g := fun s => S.L s)]
    intro s h1
    exact hL s (hs x' h s h1)

/-- The Cauchy-Riemann equations of `f = ζ + e² (P1 + i ϖ Q1)`. -/
theorem cr_toData {e : ℝ} {S : Scaled} {p : Pt} (hP : DifferentiableAt ℝ S.P1 p) (hQ : DifferentiableAt ℝ S.Q1 p)
    (h1 : 2 * dy S.P1 p = -dz S.Q1 p) (h2 : S.Q1 p + 2 * p.1 * dy S.Q1 p = dz S.P1 p) :
    2 * dy (S.toData e).P p = -dz (S.toData e).Q p ∧
      (S.toData e).Q p + 2 * p.1 * dy (S.toData e).Q p = dz (S.toData e).P p := by
  have eP : HasFDerivAt (S.toData e).P _ p := (hasFDerivAt_snd (𝕜 := ℝ) (p := p)).add (hP.hasFDerivAt.const_mul (e ^ 2))
  have eQ : HasFDerivAt (S.toData e).Q _ p := (hQ.hasFDerivAt.const_mul (e ^ 2)).const_add 1
  have a1 : dy (S.toData e).P p = e ^ 2 * dy S.P1 p := by unfold dy; rw [eP.fderiv]; simp
  have a2 : dz (S.toData e).P p = 1 + e ^ 2 * dz S.P1 p := by unfold dz; rw [eP.fderiv]; simp
  have a3 : dy (S.toData e).Q p = e ^ 2 * dy S.Q1 p := by unfold dy; rw [eQ.fderiv]; simp
  have a4 : dz (S.toData e).Q p = e ^ 2 * dz S.Q1 p := by unfold dz; rw [eQ.fderiv]; simp
  have a5 : (S.toData e).Q p = 1 + e ^ 2 * S.Q1 p := rfl
  rw [a1, a2, a3, a4, a5]
  constructor
  · linear_combination e ^ 2 * h1
  · linear_combination e ^ 2 * h2

end ExB

end

end KerrPerfectFluid
