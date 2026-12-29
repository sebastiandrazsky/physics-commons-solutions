import KerrSource.Core.Formal.Compatibility

/-! # The formal solution: symmetry of the interior rows -/

open Polynomial
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace KerrPerfectFluid

variable [Spin]

namespace ExA

noncomputable section

namespace Formal1

open ModeAlg

/-! ### Symmetry of the interior rows -/

def SyM : Subalgebra ℝ (Mu Fld) where
  carrier := {F | ∀ k, Sym (PowerSeries.coeff k F)}
  mul_mem' h h' k := by rw [PowerSeries.coeff_mul]; exact symA.sum_mem fun p _ => symA.mul_mem (h _) (h' _)
  add_mem' h h' k := by rw [map_add]; exact symA.add_mem (h k) (h' k)
  algebraMap_mem' c k := by
    rw [PowerSeries.algebraMap_apply, PowerSeries.coeff_C]; split_ifs
    · exact symA.algebraMap_mem c
    · exact symA.zero_mem
theorem sym_iff {F : Fld} : Sym F ↔ sw F = F ∧ F ∈ evA := by
  refine ⟨fun h => ⟨sw_sym h, h.2⟩, fun h => ⟨fun a b => ?_, h.2⟩⟩
  conv_lhs => rw [← h.1]
  exact cf_sw _ _ _
theorem sy_of {F : Mu Fld} (h : sM F = F) (h' : F ∈ EvM) : F ∈ SyM := fun k =>
  sym_iff.2 ⟨by rw [← coeff_sM, h], h' k⟩
theorem sy_sM {F : Mu Fld} (h : F ∈ SyM) : sM F = F := by ext1 k; rw [coeff_sM, sw_sym (h k)]
theorem sy_ev {F : Mu Fld} (h : F ∈ SyM) : F ∈ EvM := fun k => (h k).2
/-- Odd total degree. -/
def Od (F : Mu Fld) : Prop := ∀ k a b, Even (a + b) → cf (PowerSeries.coeff k F).1 a b = 0
theorem od_mul {F G : Mu Fld} (hF : Od F) (hG : Od G) : F * G ∈ EvM := fun k => by
  rw [PowerSeries.coeff_mul]
  refine evA.sum_mem fun r _ a b h => ?_
  show cf ((PowerSeries.coeff r.1 F).1 * (PowerSeries.coeff r.2 G).1) a b = 0
  rw [cf_mul]
  refine Finset.sum_eq_zero fun p hp => Finset.sum_eq_zero fun q hq => ?_
  have h1 := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
  have h2 := Finset.HasAntidiagonal.mem_antidiagonal.1 hq
  rcases Nat.even_or_odd (q.1 + p.1) with h3 | h3
  · rw [hF _ _ _ h3, zero_mul]
  · have : Even (q.2 + p.2) := by
      rw [← h1, ← h2] at h
      rw [Nat.odd_iff] at h h3; rw [Nat.even_iff]; omega
    rw [hG _ _ _ this, mul_zero]
theorem od_Dz {F : Mu Fld} (h : F ∈ EvM) : Od (mc Dz F) := fun k a b hab => by
  rw [coeff_mc, cf_Dz, h k _ _ (by rw [Nat.even_iff] at hab; rw [Nat.odd_iff]; omega), mul_zero]
theorem od_Dn {F : Mu Fld} (h : F ∈ EvM) : Od (mc Dn F) := fun k a b hab => by
  rw [coeff_mc, cf_Dn, h k _ _ (by rw [Nat.even_iff] at hab; rw [Nat.odd_iff]; omega), mul_zero]
theorem sy_cF (c : ℝ) : cF c ∈ SyM := sy_of (sM_cF c) (evM_cF c)
theorem sy_co (f : Mu ℝ) : mc (algebraMap ℝ Fld) f ∈ SyM := sy_of (real_co ⟨f, rfl⟩).1 (evM_co f)
theorem sy_K0 {a : Fld} (h : a ∈ symA) : K0 a ∈ SyM := fun k => by
  rw [PowerSeries.coeff_C]; split_ifs
  · exact h
  · exact symA.zero_mem
theorem sy_rh : rhF ∈ symA := sym_iff.2 ⟨by rw [rhF, map_mul, sw_ze, sw_et, mul_comm], ev_rh⟩
theorem sy_y : yF ∈ symA := by
  refine sym_iff.2 ⟨by rw [yF, map_smul, map_pow, map_sub, sw_ze, sw_et]; congr 1; ring, ?_⟩
  have : yF = (-1 / 4 : ℝ) • (ze ^ 2 + et ^ 2 - (2:ℝ) • rhF) := by
    rw [yF, rhF]; congr 1; rw [Algebra.smul_def, map_ofNat]; ring
  rw [this]
  exact evA.smul_mem (evA.sub_mem (evA.add_mem ev_ze2 ev_et2) (evA.smul_mem ev_rh _)) _
theorem sy_gM {F G : Mu Fld} (hF : F ∈ SyM) (hG : G ∈ SyM) : gM F G ∈ SyM := by
  refine sy_of ?_ (EvM.mul_mem (evM_cF _) (EvM.add_mem (od_mul (od_Dz (sy_ev hF)) (od_Dn (sy_ev hG))) (od_mul (od_Dn (sy_ev hF)) (od_Dz (sy_ev hG)))))
  rw [gM, map_mul, map_add, map_mul, map_mul, sM_cF, sM_mc sw_Dz, sM_mc sw_Dn, sM_mc sw_Dz, sM_mc sw_Dn, sy_sM hF, sy_sM hG, add_comm]
theorem sy_dY {F : Mu Fld} (h : F ∈ SyM) : mc dY F ∈ SyM := fun k => by
  rw [coeff_mc]
  refine sym_iff.2 ⟨sw_dv _, ev_dv fun a b hab => ?_⟩
  rw [Nat.even_iff] at hab
  show cf ((Dz _).1 - (Dn _).1) a b = 0
  rw [cf_sub, cf_Dz, cf_Dn, (h k).2 _ _ (by rw [Nat.odd_iff]; omega), (h k).2 _ _ (by rw [Nat.odd_iff]; omega)]; ring
theorem sy_La (n : ℕ) {F : Mu Fld} (h : F ∈ SyM) : mc (La n) F ∈ SyM := fun k => by rw [coeff_mc]; exact La_sym n (h k)
theorem sy_cpl (E : Mu ℝ[X]) {s : Mu Fld} (h : s ∈ SyM) : cpl E s ∈ SyM := fun k => by
  rw [cpl, PowerSeries.coeff_mk]
  refine symA.sum_mem fun i _ => ?_
  exact Algebra.adjoin_le (Set.singleton_subset_iff.2 h) (aeval_mem_adjoin_singleton ℝ s) _
theorem sy_GyM {F : Mu Fld} (h : F ∈ SyM) : GyM F ∈ SyM :=
  SyM.add_mem (SyM.add_mem (SyM.mul_mem (sy_K0 sy_y) (sy_gM h h)) (SyM.mul_mem (sy_cF _) (SyM.mul_mem (SyM.mul_mem (sy_K0 sy_y) h) (sy_dY h))))
    (SyM.mul_mem (sy_cF _) (SyM.pow_mem h 2))

theorem int_sym (t : ℝ) {w : St} (h : StS w) (K : ℕ) (i : Fin 5) : (w.ia t).rows K i ∈ SyM := by
  have r : K0 rhF ∈ SyM := sy_K0 sy_rh
  have u0 : U0F ∈ SyM := SyM.sub_mem (SyM.mul_mem (sy_cF _) r) (sy_cF _)
  have u1 : U1F ∈ SyM := SyM.sub_mem (SyM.sub_mem (SyM.mul_mem (sy_cF _) r) (SyM.mul_mem (sy_cF _) (SyM.pow_mem r 2))) (sy_cF _)
  have b1 : be1 ∈ SyM := SyM.sub_mem (SyM.mul_mem (sy_cF _) r) (SyM.mul_mem (sy_cF _) (SyM.pow_mem r 2))
  have al : w.al ∈ SyM := h.al
  have ch : w.ch ∈ SyM := h.ch
  have uu : w.uu ∈ SyM := SyM.add_mem (sy_of (sM_uh w) (ev_uh w)) h.vs
  have bb : w.bb ∈ SyM := SyM.add_mem (SyM.add_mem b1 (sy_of (sM_bhh w) (ev_bhh w))) h.bs
  have kk : w.kk ∈ SyM := SyM.add_mem (SyM.add_mem b1 (sy_of (sM_kah w) (ev_kah w))) h.ks
  have s : w.s ∈ SyM := SyM.mul_mem (sy_K0 sy_y) ch
  have a1 : (eps : Mu Fld) ∈ SyM := by rw [eps_co]; exact sy_co _
  have a2 : (csM : Mu Fld) ∈ SyM := by rw [csM_co]; exact sy_co _
  let Y : IA SyM := ⟨⟨_, a1⟩, ⟨_, a2⟩, ⟨_, sy_K0 sy_y⟩, ⟨_, u0⟩, ⟨_, u1⟩, ⟨_, uu⟩, ⟨_, bb⟩, ⟨_, kk⟩, ⟨_, al⟩, ⟨_, ch⟩,
    ⟨_, sy_cpl (w.L1 t) s⟩, ⟨_, sy_cpl (mc (scl fun n => n + 1) (w.L1 t)) s⟩,
    ⟨_, sy_cpl (mc (fun p => X * scl (fun n => 1 / (n + 1)) p) (w.Qp t)) s⟩, ⟨_, sy_cpl (w.Qp t) s⟩,
    ⟨_, sy_cpl (mc (fun p => X * scl (fun n => 1 / ((n + 1) * (n + 2))) p) (w.Qp t)) s⟩,
    ⟨_, sy_cpl (mc (scl fun n => 1 / (n + 2)) (w.L1 t)) s⟩, ⟨_, sy_co w.th⟩,
    ⟨_, sy_gM al u0⟩, ⟨_, sy_gM al u1⟩, ⟨_, sy_gM al uu⟩, ⟨_, sy_gM al bb⟩, ⟨_, sy_gM bb u0⟩, ⟨_, sy_gM bb u1⟩, ⟨_, sy_gM bb uu⟩, ⟨_, sy_gM ch bb⟩,
    ⟨_, sy_gM u0 u0⟩, ⟨_, sy_gM u0 u1⟩, ⟨_, sy_gM u0 uu⟩, ⟨_, sy_gM u1 u1⟩, ⟨_, sy_gM u1 uu⟩, ⟨_, sy_gM uu uu⟩, ⟨_, sy_GyM al⟩, ⟨_, sy_GyM ch⟩,
    ⟨_, sy_dY u0⟩, ⟨_, sy_dY u1⟩, ⟨_, sy_dY uu⟩, ⟨_, sy_dY bb⟩,
    ⟨_, sy_La 3 u0⟩, ⟨_, sy_La 3 u1⟩, ⟨_, sy_La 3 uu⟩, ⟨_, sy_La 4 bb⟩, ⟨_, sy_La 2 kk⟩, ⟨_, sy_La 5 al⟩, ⟨_, sy_La 5 ch⟩⟩
  have hY : Y.map SyM.val = w.ia t := rfl
  have := IA.rows_map SyM.val K Y i
  rw [hY] at this
  rw [this]
  exact (Y.rows K i).2

theorem rows_sym (t : ℝ) (w : St) (n K k : ℕ) (hw : w.Adm n) (hk : k < n) : (∀ i, Sym (PowerSeries.coeff k ((w.ia t).rows K i))) ∧
    SyS (PowerSeries.coeff k (w.ba.rows K epr 0)) ∧ SyS (PowerSeries.coeff k (w.ba.rows K epr 5)) ∧
    SyS (PowerSeries.coeff k (w.ba.rows K epr 6)) := by
  have h := trS_S hw
  have c := brows_cg (trS_cg n w) K
  obtain ⟨h0, -, h5, h6⟩ := sys_rows h K
  have ev := brow_even h K
  have g : ∀ i, sM ((trS n w).ba.rows K epr i) - (trS n w).ba.rows K epr i ∈ JM → SyS (PowerSeries.coeff k (w.ba.rows K epr i)) := fun i hi => by
    rw [c i k hk]
    have := hi k
    rw [map_sub, coeff_sM] at this
    exact mk_sys this (ev i k)
  exact ⟨fun i => by rw [rows_cg t (trS_cg n w) K i k hk]; exact int_sym t h K i k, g 0 h0, g 5 h5, g 6 h6⟩

end Formal1

end

end ExA

end KerrPerfectFluid
