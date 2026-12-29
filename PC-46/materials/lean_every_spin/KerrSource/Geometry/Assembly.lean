import KerrSource.Geometry.ClausesSurface
import KerrSource.Geometry.ClausesMatter
import KerrSource.Geometry.Einstein
import KerrSource.Geometry.ClausesKerrSchild

/-! The geometric half: all clauses of `Source.IsKerrSource` put together. -/

open scoped BigOperators Matrix ContDiff NNReal Matrix.Norms.Elementwise

namespace KerrPerfectFluid

noncomputable section

theorem Data.source_of_good {d : Data} {δ κ : ℝ} {e : Space ≃ₜ Space} (g : d.Good δ e κ) (hκ : κ ≤ 1 / 100)
    (nm : ∀ J G : Components, Gᵀ = G → (∀ i j, |J i j - (1 : Components) i j| ≤ κ) →
    (∀ i j, |G i j - minkowski i j| ≤ κ) → J.det ≠ 0 ∧ G.det ≠ 0 ∧ lorentzian ((J⁻¹)ᵀ * G * J⁻¹) ∧
      ((J⁻¹)ᵀ * G * J⁻¹) 0 0 < 0 ∧ ((J⁻¹)ᵀ * G * J⁻¹)⁻¹ 0 0 < 0 ∧
      ∀ u : Vector, metricPair ((J⁻¹)ᵀ * G * J⁻¹) u u = -1 → (((J⁻¹)ᵀ * G * J⁻¹) *ᵥ u) 0 < 0 → 0 < u 0) :
    (d.src δ e).IsKerrSource := by
  have body_metric : ∀ x ∈ (d.src δ e).body, (d.src δ e).metric x = d.gin δ e x := fun x hx => ite_eq_left hx
  have nmb : ∀ x ∈ (d.src δ e).body, _ := fun x hx => nm (d.J δ (e.symm x)) (d.gpre (e.symm x)) (d.gpre_symm _)
    (g.Jnear _) (g.gnear _ (by have : sq (e.symm x) - 1 ≤ 0 := hx; linarith))
  have three : ∀ x, lorentzian ((d.src δ e).metric x) ∧ (d.src δ e).metric x 0 0 < 0 ∧
      ((d.src δ e).metric x)⁻¹ 0 0 < 0 := by
    intro x
    rcases le_total ((d.src δ e).surface x) 0 with hx | hx
    · obtain ⟨-, -, h1, h2, h3, -⟩ := nmb x hx
      rw [body_metric x hx]; exact ⟨h1, h2, h3⟩
    · obtain ⟨h1, h2⟩ := d.cl_exterior g hκ x hx
      rw [h2]; exact Data.ks_clauses g.sol.M_pos h1
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := d.cl_surface g hκ
  obtain ⟨r1, r2, r3⟩ := d.cl_regular g hκ
  obtain ⟨m1, m2, m3⟩ := d.cl_smooth_matter g hκ
  obtain ⟨p1, p2⟩ := d.cl_pressure g
  exact
  { positiveMass := g.sol.M_pos
    nonzeroSpin := g.sol.a_ne
    smoothSurface := s1
    regularSurface := s2
    connectedInterior := s3
    compactBody := s4
    connectedExterior := s5
    invariantSurface := s6
    lorentzSignature := fun x => (three x).1
    stationaryFieldTimelike := fun x => (three x).2.1
    spacelikeTimeSlices := fun x => (three x).2.2
    metricAxial := fun θ x => (d.cl_axial g θ x).1
    globalC1 := r1
    interiorSmooth := r2
    bodyC2 := r3
    exteriorKerr := fun x hx => by
      obtain ⟨h1, h2⟩ := d.cl_exterior g hκ x hx
      refine ⟨?_, h2⟩
      have hM := g.sol.M_pos
      show exteriorRadiusLimit d.M d.a < _
      refine lt_of_le_of_lt ?_ h1
      unfold exteriorRadiusLimit
      split_ifs
      · have : Real.sqrt (d.M ^ 2 - d.a ^ 2) ≤ d.M := Real.sqrt_le_iff.2 ⟨hM.le, by linarith [sq_nonneg d.a]⟩
        linarith
      · linarith
    densityC1 := m1
    pressureC1 := m2
    velocityC1 := m3
    matterAxial := fun θ x _ => (d.cl_axial g θ x).2
    positiveDensity := fun x hx => by
      have hb : x ∈ (d.src δ e).body := le_of_lt (show (d.src δ e).surface x < 0 from hx)
      have h1 := p1 x hb
      have h2 := g.sol.eps_pos
      show 0 < (d.src δ e).pressure x + d.eps
      linarith
    nonnegativePressure := p1
    pressureFreeBoundary := p2
    futureUnitVelocity := fun x hx => by
      obtain ⟨-, h2, h3⟩ := d.cl_unit g hκ hx
      rw [body_metric x hx]
      exact ⟨(nmb x hx).2.2.2.2.2 _ h2 h3, h2⟩
    noBoundaryFlow := d.cl_noflow g hκ
    fluidRotation := d.cl_rotation g hκ
    eosC1 := (contDiff_id.sub contDiff_const).contDiffOn
    causalEos := fun ρ _ => by
      have : deriv (d.src δ e).eos ρ = 1 := by
        show deriv (fun ρ => ρ - d.eps) ρ = 1
        simp
      rw [this]; norm_num
    pressureLaw := fun x _ => by show _ = _ + d.eps - d.eps; rw [add_sub_cancel_right]; rfl
    einsteinEquation := fun X hX => by
      have hb : X ∈ (d.src δ e).body := le_of_lt (show (d.src δ e).surface X < 0 from hX)
      obtain ⟨u1, u2, -⟩ := d.cl_unit g hκ hb
      obtain ⟨j1, j2, -, -, -, -⟩ := nmb X hb
      have hev : (d.src δ e).metric =ᶠ[nhds X] d.gin δ e := by
        have : (d.src δ e).interior ∈ nhds X := (isOpen_lt s1.continuous continuous_const).mem_nhds hX
        filter_upwards [this] with y hy using body_metric y (le_of_lt (show (d.src δ e).surface y < 0 from hy))
      have hE : einsteinTensor (d.src δ e).metric X = einsteinTensor (d.gin δ e) X := by
        simp only [einsteinTensor, ricci_congr hev, hev.self_of_nhds]
        rfl
      rw [hE, body_metric X hb]
      have hx1 : sq (e.symm X) < 1 := by have : sq (e.symm X) - 1 < 0 := hX; linarith
      have hp0 := p1 X hb
      have hp0' : 0 ≤ d.tp (pc (e.symm X)) / 2 := hp0
      have hn : 0 < d.tp (pc (e.symm X)) + d.eps := by linarith [g.sol.eps_pos]
      have hsym : (d.gin δ e X)ᵀ = d.gin δ e X := by
        simp only [Data.gin, Matrix.transpose_mul, Matrix.transpose_transpose, d.gpre_symm, Matrix.mul_assoc]
      have hdet : (d.gin δ e X).det ≠ 0 := by
        simp only [Data.gin, Matrix.det_mul, Matrix.det_transpose]
        have : (d.J δ (e.symm X))⁻¹.det ≠ 0 :=
          (Matrix.isUnit_nonsing_inv_det _ (isUnit_iff_ne_zero.mpr j1)).ne_zero
        exact mul_ne_zero (mul_ne_zero this j2) this
      exact einstein_of_ricci hsym hdet (Real.sqrt_pos.mpr hn) u1 u2
        (by rw [Real.sq_sqrt hn.le]; ring) (d.ricci_all g hκ hx1) }

theorem geometry_main' {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    ∃ ε > 0, ∀ d : Data, d.IsSol δ → d.Small δ ε → ∃ s : Source, s.IsKerrSource := by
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
  exact ⟨d.src δ e, d.source_of_good (κ := κ) ⟨hδ, hδ1, hd, hs0, hs0.M_le, he, hsm,
    fun x => by rw [he]; exact (hn x).2.1, fun x => (hn x).2.2, H1 d hd hs1⟩ hκ1 nm⟩

end

end KerrPerfectFluid
