import KerrSource.Core.Estimate.OtherFields

/-! # The a priori estimate -/

open Polynomial Set
open scoped ENNReal NNReal

namespace KerrPerfectFluid

variable [Spin]

namespace ExA

noncomputable section

variable {fx : Fx}

theorem Par.In.mono {p : Par fx} {u : Pth p.toRd} {w : St} {δ δ' r r' n n' : ℝ≥0} (h : p.In u δ r n w) (h1 : δ ≤ δ') (h2 : r ≤ r')
    (h3 : n ≤ n') : p.In u δ' r' n' w :=
  ⟨h.toAp, ⟨h.R.trans (by exact_mod_cast h1), h.ϖ.trans (by exact_mod_cast h1), h.path.trans (by exact_mod_cast h1)⟩,
    h.size.trans (by exact_mod_cast h2), h.hν.trans (by exact_mod_cast h3)⟩

/-- `X = O(ν)`. -/
def ChO (fx : Fx) (X : ∀ p : Par fx, Pth p.toRd → St → ℝ≥0∞) : Prop := Chn fx fun C p u w => X p u w ≤ C * ENNReal.ofReal p.ν

theorem ChO.add {X Y : ∀ p : Par fx, Pth p.toRd → St → ℝ≥0∞} (hX : ChO fx X) (hY : ChO fx Y) :
    ChO fx fun p u w => X p u w + Y p u w := by
  obtain ⟨d1, p1, H1⟩ := hX
  obtain ⟨d2, p2, H2⟩ := hY
  refine ⟨min d1 d2, lt_min p1 p2, fun Ro ϖ h0 h1 => ?_⟩
  have e1 : ϖ ≤ d1 := h1.trans (by exact_mod_cast min_le_left d1 d2)
  have e2 : ϖ ≤ d2 := h1.trans (by exact_mod_cast min_le_right d1 d2)
  obtain ⟨C1, r1, n1, a1, b1, K1⟩ := H1 Ro ϖ h0 e1
  obtain ⟨C2, r2, n2, a2, b2, K2⟩ := H2 Ro ϖ h0 e2
  refine ⟨C1 + C2, min r1 r2, min n1 n2, lt_min a1 a2, lt_min b1 b2, fun p u w hR hϖ h => ?_⟩
  have x1 := K1 p u w hR hϖ (h.mono (min_le_left _ _) (min_le_left _ _) (min_le_left _ _))
  have x2 := K2 p u w hR hϖ (h.mono (min_le_right _ _) (min_le_right _ _) (min_le_right _ _))
  calc X p u w + Y p u w ≤ C1 * ENNReal.ofReal p.ν + C2 * ENNReal.ofReal p.ν := add_le_add x1 x2
    _ = ((C1 + C2 : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal p.ν := by rw [ENNReal.coe_add, add_mul]

theorem ChO.le {X Y : ∀ p : Par fx, Pth p.toRd → St → ℝ≥0∞} (hX : ChO fx X) (h : ∀ p u w, Y p u w ≤ X p u w) : ChO fx Y := by
  obtain ⟨d1, p1, H1⟩ := hX
  refine ⟨d1, p1, fun Ro ϖ h0 h1 => ?_⟩
  obtain ⟨C1, r1, n1, a1, b1, K1⟩ := H1 Ro ϖ h0 h1
  exact ⟨C1, r1, n1, a1, b1, fun p u w hR hϖ hh => (h p u w).trans (K1 p u w hR hϖ hh)⟩

/-- The whole size is `O(ν)`. -/
theorem ch_all (fx : Fx) : ChO fx fun p u w => p.sz u w := by
  have A : ChO fx _ := ch_laws fx
  have B : ChO fx _ := ch_b fx
  have K : ChO fx _ := ch_k fx
  have V : ChO fx _ := ch_v fx
  have F : ChO fx _ := ch_F fx
  have R : ChO fx _ := ch_rr fx
  have X : ChO fx _ := ch_X fx
  refine (A.add (((B.add K).add (V.add F)).add (X.add R))).le fun p u w => ?_
  unfold Par.sz
  generalize p.lN 2 w.E + p.lN 0 w.be + p.szc u (w.dch fx) + p.sz3 u (w.dal fx) = a
  generalize p.sz3 u w.bs = b1
  generalize ‖p.bd u 3 _ w.hs‖ₑ = b2
  generalize ‖p.bd u 3 _ w.bS‖ₑ = b3
  generalize p.szk u w.ks = k
  generalize p.sz3 u (w.dvs fx) = v
  generalize p.sz3 u (w.dFh fx) = f
  generalize ‖p.bd u 3 _ (w.drr fx)‖ₑ = r
  generalize ‖p.bd u 1 _ (w.dX fx)‖ₑ = x
  generalize ‖p.co (w.dth fx)‖ₑ = t
  calc a + (b1 + k + v + f) + (x + r + t) ≤ a + (b1 + k + v + f) + (x + r + t) + (b2 + b3) := le_self_add
    _ = a + (b1 + b2 + b3 + k + (v + f) + (x + t + r)) := by ring

/-- The a priori estimate; see `apriori`. -/
theorem apriori' (fx : Fx) (δm : ℝ≥0) (hm : 0 < δm) : ∃ δ R1 : ℝ≥0, 0 < δ ∧ δ ≤ δm ∧ 1 ≤ δ * R1 ∧ ∀ Ro ϖ : ℝ, R1 ≤ Ro → 0 < ϖ → ϖ ≤ δ → ∃ r0 ν0 : ℝ≥0, 0 < r0 ∧ r0 ≤ 1 ∧ 0 < ν0 ∧ ν0 ≤ 1 ∧
    ∀ p : Par fx, p.Ro = Ro → p.ϖ = ϖ → ∀ (u : Pth p.toRd) (w : St), p.In u δ r0 ν0 w →
      p.sz u w ≤ r0 / 2 ∧ p.pN u ≤ δ / 2 := by
  obtain ⟨da, pa, HA⟩ := ch_all fx
  obtain ⟨Cl, dl, pl, HL⟩ := path_reg fx
  set δ : ℝ≥0 := min δm (min da (dl / 4)) with hδ
  have dpos : 0 < δ := lt_min hm (lt_min pa (by positivity))
  have da' : δ ≤ da := (min_le_right _ _).trans (min_le_left _ _)
  have dl' : 4 * δ ≤ dl := by
    have : δ ≤ dl / 4 := (min_le_right _ _).trans (min_le_right _ _)
    calc 4 * δ ≤ 4 * (dl / 4) := by gcongr
      _ = dl := by field_simp
  refine ⟨δ, (4 * Cl + 1) / δ, dpos, min_le_left _ _, ?_, fun Ro ϖ hR h0 h1 => ?_⟩
  · rw [mul_div_cancel₀ _ dpos.ne']; exact le_add_self
  obtain ⟨C, ra, na, pra, pna, K⟩ := HA Ro ϖ h0 (h1.trans (by exact_mod_cast da'))
  let W : ℝ≥0 := ⟨ϖ, h0.le⟩
  have Wp : 0 < W := h0
  set r0 : ℝ≥0 := min (min ra 1) (δ * W ^ 2 / (4 * Cl + 1)) with hr0
  have r0p : 0 < r0 := lt_min (lt_min pra one_pos) (by positivity)
  set ν0 : ℝ≥0 := min (min na 1) (r0 / (2 * C + 1)) with hν0
  have n0p : 0 < ν0 := lt_min (lt_min pna one_pos) (by positivity)
  refine ⟨r0, ν0, r0p, (min_le_left _ _).trans (min_le_right _ _), n0p, (min_le_left _ _).trans (min_le_right _ _), ?_⟩
  intro p eR eϖ u w h
  have i1 := K p u w eR eϖ (h.mono da' ((min_le_left _ _).trans (min_le_left _ _)) ((min_le_left _ _).trans (min_le_left _ _)))
  constructor
  · -- `C ν ≤ r₀/2`
    refine i1.trans ?_
    have a1 : ENNReal.ofReal p.ν ≤ ν0 := by
      rw [← ENNReal.ofReal_coe_nnreal]; exact ENNReal.ofReal_le_ofReal h.hν
    have a2 : C * ν0 ≤ r0 / 2 := by
      have : ν0 ≤ r0 / (2 * C + 1) := min_le_right _ _
      calc C * ν0 ≤ C * (r0 / (2 * C + 1)) := by gcongr
        _ = r0 * (C / (2 * C + 1)) := by ring
        _ ≤ r0 * (1 / 2) := by
          refine mul_le_mul' le_rfl ?_
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          calc C * 2 = 2 * C := mul_comm _ _
            _ ≤ 1 * (2 * C + 1) := by rw [one_mul]; exact le_self_add
        _ = r0 / 2 := by ring
    calc (C : ℝ≥0∞) * ENNReal.ofReal p.ν ≤ C * ν0 := by gcongr
      _ = ((C * ν0 : ℝ≥0) : ℝ≥0∞) := (ENNReal.coe_mul _ _).symm
      _ ≤ ((r0 / 2 : ℝ≥0) : ℝ≥0∞) := by exact_mod_cast a2
      _ = r0 / 2 := by rw [ENNReal.coe_div two_ne_zero]; rfl
  · -- the path
    have sc : p.szc u (w.dch fx) ≤ r0 := by
      refine le_trans ?_ h.size
      unfold Par.sz
      calc p.szc u (w.dch fx) ≤ p.lN 2 w.E + p.lN 0 w.be + p.szc u (w.dch fx) := le_add_self
        _ ≤ _ := le_self_add
        _ ≤ _ := le_self_add
        _ ≤ _ := le_self_add
    have wi : ENNReal.ofReal (p.ϖ⁻¹ ^ 2) = (((W⁻¹) ^ 2 : ℝ≥0) : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_coe_nnreal]; congr 1; rw [eϖ]; push_cast; rfl
    have y1 : (W⁻¹) ^ 2 * r0 ≤ δ / (4 * Cl + 1) := by
      have : r0 ≤ δ * W ^ 2 / (4 * Cl + 1) := min_le_right _ _
      calc (W⁻¹) ^ 2 * r0 ≤ (W⁻¹) ^ 2 * (δ * W ^ 2 / (4 * Cl + 1)) := by gcongr
        _ = δ / (4 * Cl + 1) := by field_simp
    have y2 : ENNReal.ofReal (p.ϖ⁻¹ ^ 2) * p.szc u (w.dch fx) ≤ ((δ / (4 * Cl + 1) : ℝ≥0) : ℝ≥0∞) := by
      rw [wi]
      calc (((W⁻¹) ^ 2 : ℝ≥0) : ℝ≥0∞) * p.szc u (w.dch fx) ≤ (((W⁻¹) ^ 2 : ℝ≥0) : ℝ≥0∞) * r0 := by gcongr
        _ = (((W⁻¹) ^ 2 * r0 : ℝ≥0) : ℝ≥0∞) := (ENNReal.coe_mul _ _).symm
        _ ≤ _ := by exact_mod_cast y1
    have y3 : δ / (4 * Cl + 1) ≤ δ := div_le_self (zero_le) le_add_self
    have z1 : ENNReal.ofReal p.Ro⁻¹ ≤ δ := by
      rw [← ENNReal.ofReal_coe_nnreal]; exact ENNReal.ofReal_le_ofReal h.R
    have z2 : ENNReal.ofReal p.ϖ ≤ δ := by
      rw [← ENNReal.ofReal_coe_nnreal]; exact ENNReal.ofReal_le_ofReal h.ϖ
    have z3 : ENNReal.ofReal p.Ro⁻¹ ≤ ((δ / (4 * Cl + 1) : ℝ≥0) : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_coe_nnreal]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [eR]
      have q : (((4 * Cl + 1) / δ : ℝ≥0) : ℝ) ≤ Ro := hR
      have q0 : (0:ℝ) < (((4 * Cl + 1) / δ : ℝ≥0) : ℝ) := by
        have : (0 : ℝ≥0) < (4 * Cl + 1) / δ := by positivity
        exact_mod_cast this
      calc Ro⁻¹ ≤ (((4 * Cl + 1) / δ : ℝ≥0) : ℝ)⁻¹ := inv_anti₀ q0 q
        _ = ((δ / (4 * Cl + 1) : ℝ≥0) : ℝ) := by push_cast; rw [inv_div]
    have et : p.eta u w ≤ dl := by
      unfold Par.eta
      calc _ ≤ (δ : ℝ≥0∞) + δ + δ + δ := add_le_add (add_le_add (add_le_add z1 z2) h.path) (y2.trans (by exact_mod_cast y3))
        _ = ((4 * δ : ℝ≥0) : ℝ≥0∞) := by push_cast; ring
        _ ≤ dl := by exact_mod_cast dl'
    have sm : p.Sm dl u := (h.mono (δ' := dl) ((le_mul_of_one_le_left (zero_le) (by norm_num)).trans dl') le_rfl le_rfl).toSm
    have g := HL p u w sm h.adp et
    refine g.trans ?_
    have b1 : Cl * (δ / (4 * Cl + 1) + δ / (4 * Cl + 1)) ≤ δ / 2 := by
      calc Cl * (δ / (4 * Cl + 1) + δ / (4 * Cl + 1)) = δ * (2 * Cl / (4 * Cl + 1)) := by ring
        _ ≤ δ * (1 / 2) := by
          refine mul_le_mul' le_rfl ?_
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          calc 2 * Cl * 2 = 4 * Cl := by ring
            _ ≤ 1 * (4 * Cl + 1) := by rw [one_mul]; exact le_self_add
        _ = δ / 2 := by ring
    calc (Cl : ℝ≥0∞) * (ENNReal.ofReal p.Ro⁻¹ + ENNReal.ofReal (p.ϖ⁻¹ ^ 2) * p.szc u (w.dch fx))
        ≤ Cl * (((δ / (4 * Cl + 1) : ℝ≥0) : ℝ≥0∞) + ((δ / (4 * Cl + 1) : ℝ≥0) : ℝ≥0∞)) := by gcongr
      _ = ((Cl * (δ / (4 * Cl + 1) + δ / (4 * Cl + 1)) : ℝ≥0) : ℝ≥0∞) := by push_cast; rfl
      _ ≤ ((δ / 2 : ℝ≥0) : ℝ≥0∞) := by exact_mod_cast b1
      _ = δ / 2 := by rw [ENNReal.coe_div two_ne_zero]; rfl

end

end ExA

end KerrPerfectFluid
