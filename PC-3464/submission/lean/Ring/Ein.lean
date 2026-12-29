import Ring.Cons
/-! Einstein and Maxwell equations in `Sm Ω` for a solution of the first-order system. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 4000000
namespace Ring5
namespace Sm
open Matrix
variable {Ω : Set (ℝ × ℝ)} {hΩ : IsOpen Ω}
theorem half_ap (p : Ω) : (half : Sm Ω) p = 1 / 2 := rfl
theorem dk_half (i) : dk hΩ i (half : Sm Ω) = 0 := (dk hΩ i).map_algebraMap _
theorem dk_alg (i) (r : ℝ) : dk hΩ i (algebraMap ℝ (Sm Ω) r) = 0 := (dk hΩ i).map_algebraMap _
theorem n2 (p : Ω) : (2 : Sm Ω) p = 2 := ofNat_ap 2 p
theorem n3 (p : Ω) : (3 : Sm Ω) p = 3 := ofNat_ap 3 p
theorem n4 (p : Ω) : (4 : Sm Ω) p = 4 := ofNat_ap 4 p
theorem n6 (p : Ω) : (6 : Sm Ω) p = 6 := ofNat_ap 6 p
theorem n8 (p : Ω) : (8 : Sm Ω) p = 8 := ofNat_ap 8 p
theorem n16 (p : Ω) : (16 : Sm Ω) p = 16 := ofNat_ap 16 p
namespace Sol
variable (S : Sol hΩ) (k : ℝ)
/-- conformal factor `χ = k X / s²` -/
noncomputable def ch : Sm Ω := algebraMap ℝ _ k * (S.X * (S.si * S.si))
noncomputable def chi : Sm Ω := algebraMap ℝ _ k⁻¹ * (S.Xi * (S.s * S.s))
noncomputable def hh : Fin 2 → Sm Ω := ![-(S.ch k * S.gui), S.ch k * S.gvi]
noncomputable def HH : Fin 2 → Sm Ω := ![-(S.gu * S.chi k), S.gv * S.chi k]
theorem kk {k : ℝ} (hk : k ≠ 0) : algebraMap ℝ (Sm Ω) k * algebraMap ℝ _ k⁻¹ = 1 := by
  rw [← map_mul, mul_inv_cancel₀ hk, map_one]
theorem hch {k : ℝ} (hk : k ≠ 0) : S.ch k * S.chi k = 1 := by
  rw [ch, chi]
  linear_combination (S.X * S.Xi * S.s ^ 2 * S.si ^ 2) * kk hk + S.s ^ 2 * S.si ^ 2 * S.hX + S.hs2
noncomputable def cf {k : ℝ} (hk : k ≠ 0) : Cf hΩ (S.hh k) (S.HH k) where
  c := S.ch k
  ci := S.chi k
  lu := S.La 0 - 2 * S.si
  lv := S.La 1 + 2 * S.si
  gu := S.gu
  gv := S.gv
  gui := S.gui
  gvi := S.gvi
  gu1 := S.gu1
  gv1 := S.gv1
  hc := S.hch hk
  hu := S.hgu
  hv := S.hgv
  cu := by rw [ch]; simp only [Derivation.leibniz, smul_eq_mul, dk_alg, S.dsi0, S.hLa]; ring
  cv := by rw [ch]; simp only [Derivation.leibniz, smul_eq_mul, dk_alg, S.dsi1, S.hLa]; ring
  u0 := S.gu0
  u1 := S.guv
  v0 := S.gvu
  v1 := S.gv0
  h0 := rfl
  h1 := rfl
  H0 := rfl
  H1 := rfl
section tab
variable {k} (hk : k ≠ 0)
include hk
theorem g000 : G2 hΩ (S.hh k) (S.HH k) 0 0 0 = half * (S.La 0 - 2 * S.si - S.ga 0) := (S.cf hk).g000
theorem g001 : G2 hΩ (S.hh k) (S.HH k) 0 0 1 = half * (S.La 1 + 2 * S.si) := (S.cf hk).g001
theorem g010 : G2 hΩ (S.hh k) (S.HH k) 0 1 0 = half * (S.La 1 + 2 * S.si) := (S.cf hk).g010
theorem g011 : G2 hΩ (S.hh k) (S.HH k) 0 1 1 = half * (S.gu * S.gvi * (S.La 0 - 2 * S.si)) := (S.cf hk).g011
theorem g111 : G2 hΩ (S.hh k) (S.HH k) 1 1 1 = half * (S.La 1 + 2 * S.si - S.ga 1) := (S.cf hk).g111
theorem g110 : G2 hΩ (S.hh k) (S.HH k) 1 1 0 = half * (S.La 0 - 2 * S.si) := (S.cf hk).g110
theorem g101 : G2 hΩ (S.hh k) (S.HH k) 1 0 1 = half * (S.La 0 - 2 * S.si) := (S.cf hk).g101
theorem g100 : G2 hΩ (S.hh k) (S.HH k) 1 0 0 = half * (S.gv * S.gui * (S.La 1 + 2 * S.si)) := (S.cf hk).g100
theorem SS0 : SS hΩ S.gm S.Km (S.hh k) (S.HH k) 0 = S.La 0 - 4 * S.si := by
  rw [SS, trPP hΩ S.gK S.gsym S.Ksym, Fin.sum_univ_two, S.g000 hk, S.g110 hk, S.ta0']
  linear_combination (S.La 0 - 4 * S.si) * two_half (Ω := Ω)
theorem SS1 : SS hΩ S.gm S.Km (S.hh k) (S.HH k) 1 = S.La 1 + 4 * S.si := by
  rw [SS, trPP hΩ S.gK S.gsym S.Ksym, Fin.sum_univ_two, S.g001 hk, S.g111 hk, S.ta1']
  linear_combination (S.La 1 + 4 * S.si) * two_half (Ω := Ω)
end tab
theorem dXi (i) : dk hΩ i S.Xi = -(S.Xi * S.La i) := by rw [Cf.dinv i S.hX, La]; ring
theorem La00 : dk hΩ 0 (S.La 0) = S.Xi * dk hΩ 0 (dk hΩ 0 S.X) - S.La 0 ^ 2 := by
  rw [La, Derivation.leibniz, S.dXi, La]; simp only [smul_eq_mul]; ring
theorem La11 : dk hΩ 1 (S.La 1) = S.Xi * dk hΩ 1 (dk hΩ 1 S.X) - S.La 1 ^ 2 := by
  rw [La, Derivation.leibniz, S.dXi, La]; simp only [smul_eq_mul]; ring
theorem La01 : dk hΩ 1 (S.La 0) = dk hΩ 0 (S.La 1) := by
  rw [La, La, Derivation.leibniz, Derivation.leibniz, S.dXi, S.dXi, dkc, La, La]; simp only [smul_eq_mul]; ring
theorem ga0 : dk hΩ 0 (S.ga 0) = S.gu2 * S.gui - S.ga 0 ^ 2 := by
  show dk hΩ 0 (S.gu1 * S.gui) = S.gu2 * S.gui - (S.gu1 * S.gui) ^ 2
  rw [Derivation.leibniz, Cf.dinv 0 S.hgu, S.gu0, S.gu10]; simp only [smul_eq_mul]; ring
theorem ga1 : dk hΩ 1 (S.ga 1) = S.gv2 * S.gvi - S.ga 1 ^ 2 := by
  show dk hΩ 1 (S.gv1 * S.gvi) = S.gv2 * S.gvi - (S.gv1 * S.gvi) ^ 2
  rw [Derivation.leibniz, Cf.dinv 1 S.hgv, S.gv0, S.gv10]; simp only [smul_eq_mul]; ring
theorem ga10 : dk hΩ 1 (S.ga 0) = 0 := by
  show dk hΩ 1 (S.gu1 * S.gui) = 0
  rw [Derivation.leibniz, Cf.dinv 1 S.hgu, S.guv, S.gu1v]; simp
theorem ga01 : dk hΩ 0 (S.ga 1) = 0 := by
  show dk hΩ 0 (S.gv1 * S.gvi) = 0
  rw [Derivation.leibniz, Cf.dinv 0 S.hgv, S.gvu, S.gv1u]; simp
section ein
variable {k} (hk : k ≠ 0)
include hk
theorem rhs_uv (i j) (hij : i ≠ j) : rhs hΩ S.gm S.Km (S.hh k) (S.HH k) S.Av (ka i) (ka j) = 3 * half * Ph hΩ S.Km S.Av i j := by
  rw [rhs, FF_kk, blk_kk, if_neg hij, c32]; ring
theorem ric_uv : ricci hΩ (blk S.gm (S.hh k)) (blk S.Km (S.HH k)) (ka 0) (ka 1) = 3 * half * Ph hΩ S.Km S.Av 0 1 := by
  rw [ric_kk, PPPP hΩ S.gK S.gsym S.Ksym]
  simp only [Fin.sum_univ_two, S.g000 hk, S.g001 hk, S.g010 hk, S.g011 hk, S.g100 hk, S.g101 hk, S.g110 hk, S.g111 hk, S.SS0 hk, S.SS1 hk]
  have d2 : ∀ i, dk hΩ i (2 : Sm Ω) = 0 := fun i => (dk hΩ i).map_natCast 2
  have d4 : ∀ i, dk hΩ i (4 : Sm Ω) = 0 := fun i => (dk hΩ i).map_natCast 4
  simp only [Derivation.leibniz, smul_eq_mul, map_add, map_sub, dk_half, d2, d4, S.dsi0, S.dsi1, S.La01]
  have h := S.C1
  have e1 := S.hgu; have e2 := S.hgv
  ext p
  replace h := congrArg (fun f : Sm Ω => f p) h
  replace e1 := congrArg (fun f : Sm Ω => f p) e1
  replace e2 := congrArg (fun f : Sm Ω => f p) e2
  simp only [add_ap, sub_ap, mul_ap, neg_ap, pow_ap, zero_ap, one_ap, half_ap, n2, n3, n4, n6, n8, n16] at h e1 e2 ⊢
  linear_combination -(1 / 4) * h - (1 / 4) * (S.La 1 p + 2 * S.si p) * (S.La 0 p - 2 * S.si p) * (S.gv p * S.gvi p * e1 + e2)
theorem rhs_uu : rhs hΩ S.gm S.Km (S.hh k) (S.HH k) S.Av (ka 0) (ka 0) = Ph hΩ S.Km S.Av 0 0 + half * (S.gv * S.gui) * Ph hΩ S.Km S.Av 1 1 := by
  rw [rhs, FF_kk, blk_kk, if_pos rfl, c32, fsSq_eq, Fin.sum_univ_two]
  show 3 * half * (Ph hΩ S.Km S.Av 0 0 - algebraMap ℝ _ (1 / 6) * -(S.ch k * S.gui) * (2 * (-(S.gu * S.chi k) * Ph hΩ S.Km S.Av 0 0 + S.gv * S.chi k * Ph hΩ S.Km S.Av 1 1))) = _
  have h := S.hch hk; have e1 := S.hgu
  ext p
  replace h := congrArg (fun f : Sm Ω => f p) h
  replace e1 := congrArg (fun f : Sm Ω => f p) e1
  simp only [add_ap, sub_ap, mul_ap, neg_ap, pow_ap, zero_ap, one_ap, half_ap, n2, n3, n4, n6, n8, n16, alg_ap] at h e1 ⊢
  linear_combination (-(1 / 2) * S.gu p * S.gui p * Ph hΩ S.Km S.Av 0 0 p + 1 / 2 * S.gui p * S.gv p * Ph hΩ S.Km S.Av 1 1 p) * h - 1 / 2 * Ph hΩ S.Km S.Av 0 0 p * e1
theorem rhs_vv : rhs hΩ S.gm S.Km (S.hh k) (S.HH k) S.Av (ka 1) (ka 1) = Ph hΩ S.Km S.Av 1 1 + half * (S.gu * S.gvi) * Ph hΩ S.Km S.Av 0 0 := by
  rw [rhs, FF_kk, blk_kk, if_pos rfl, c32, fsSq_eq, Fin.sum_univ_two]
  show 3 * half * (Ph hΩ S.Km S.Av 1 1 - algebraMap ℝ _ (1 / 6) * (S.ch k * S.gvi) * (2 * (-(S.gu * S.chi k) * Ph hΩ S.Km S.Av 0 0 + S.gv * S.chi k * Ph hΩ S.Km S.Av 1 1))) = _
  have h := S.hch hk; have e1 := S.hgv
  ext p
  replace h := congrArg (fun f : Sm Ω => f p) h
  replace e1 := congrArg (fun f : Sm Ω => f p) e1
  simp only [add_ap, sub_ap, mul_ap, neg_ap, pow_ap, zero_ap, one_ap, half_ap, n2, n3, n4, n6, n8, n16, alg_ap] at h e1 ⊢
  linear_combination (-(1 / 2) * S.gv p * S.gvi p * Ph hΩ S.Km S.Av 1 1 p + 1 / 2 * S.gvi p * S.gu p * Ph hΩ S.Km S.Av 0 0 p) * h - 1 / 2 * Ph hΩ S.Km S.Av 1 1 p * e1
theorem ein_uu : ricci hΩ (blk S.gm (S.hh k)) (blk S.Km (S.HH k)) (ka 0) (ka 0) = rhs hΩ S.gm S.Km (S.hh k) (S.HH k) S.Av (ka 0) (ka 0) := by
  rw [rhs_uu S hk, ric_kk, PPPP hΩ S.gK S.gsym S.Ksym]
  simp only [Fin.sum_univ_two, S.g000 hk, S.g001 hk, S.g010 hk, S.g011 hk, S.g100 hk, S.g101 hk, S.g110 hk, S.g111 hk, S.SS0 hk, S.SS1 hk]
  have d2 : ∀ i, dk hΩ i (2 : Sm Ω) = 0 := fun i => (dk hΩ i).map_natCast 2
  have d4 : ∀ i, dk hΩ i (4 : Sm Ω) = 0 := fun i => (dk hΩ i).map_natCast 4
  simp only [Derivation.leibniz, smul_eq_mul, map_add, map_sub, dk_half, d2, d4, S.dsi0, S.dsi1, S.La00, S.La11, S.ga0, S.ga1,
    Cf.dinv 1 S.hgu, Cf.dinv 0 S.hgv, S.guv, S.gvu, S.gu0, S.gv0, S.hg0, S.hg1]
  have h := S.C2
  have h' := S.C3
  have e1 := S.hgu
  ext p
  replace h := congrArg (fun f : Sm Ω => f p) h
  replace h' := congrArg (fun f : Sm Ω => f p) h'
  replace e1 := congrArg (fun f : Sm Ω => f p) e1
  simp only [add_ap, sub_ap, mul_ap, neg_ap, pow_ap, zero_ap, one_ap, half_ap, n2, n3, n4, n6, n8, n16] at h h' e1 ⊢
  have hn : S.gu p ≠ 0 := left_ne_zero_of_mul_eq_one e1
  apply mul_left_cancel₀ hn
  linear_combination -(1 / 8) * h - (1 / 8) * h' + ((1 / 2 * S.gv p * S.ga 1 p * (S.La 1 p + 2 * S.si p) + 1 / 2 * S.gv p * (S.Xi p * dk hΩ 1 (dk hΩ 1 S.X) p - S.La 1 p ^ 2 + 2 * S.si p ^ 2) + 1 / 2 * S.gv p * (S.La 1 p + 2 * S.si p) * (S.La 1 p + 4 * S.si p) - 1 / 2 * S.gv p * (S.La 1 p + 2 * S.si p) ^ 2 - 1 / 2 * S.gu2 p) - 1 / 2 * S.gv p * Ph hΩ S.Km S.Av 1 1 p) * e1
theorem ein_vv : ricci hΩ (blk S.gm (S.hh k)) (blk S.Km (S.HH k)) (ka 1) (ka 1) = rhs hΩ S.gm S.Km (S.hh k) (S.HH k) S.Av (ka 1) (ka 1) := by
  rw [rhs_vv S hk, ric_kk, PPPP hΩ S.gK S.gsym S.Ksym]
  simp only [Fin.sum_univ_two, S.g000 hk, S.g001 hk, S.g010 hk, S.g011 hk, S.g100 hk, S.g101 hk, S.g110 hk, S.g111 hk, S.SS0 hk, S.SS1 hk]
  have d2 : ∀ i, dk hΩ i (2 : Sm Ω) = 0 := fun i => (dk hΩ i).map_natCast 2
  have d4 : ∀ i, dk hΩ i (4 : Sm Ω) = 0 := fun i => (dk hΩ i).map_natCast 4
  simp only [Derivation.leibniz, smul_eq_mul, map_add, map_sub, dk_half, d2, d4, S.dsi0, S.dsi1, S.La00, S.La11, S.ga0, S.ga1,
    Cf.dinv 1 S.hgu, Cf.dinv 0 S.hgv, S.guv, S.gvu, S.gu0, S.gv0, S.hg0, S.hg1]
  have h := S.C2
  have h' := S.C3
  have e1 := S.hgv
  ext p
  replace h := congrArg (fun f : Sm Ω => f p) h
  replace h' := congrArg (fun f : Sm Ω => f p) h'
  replace e1 := congrArg (fun f : Sm Ω => f p) e1
  simp only [add_ap, sub_ap, mul_ap, neg_ap, pow_ap, zero_ap, one_ap, half_ap, n2, n3, n4, n6, n8, n16] at h h' e1 ⊢
  have hn : S.gv p ≠ 0 := left_ne_zero_of_mul_eq_one e1
  apply mul_left_cancel₀ hn
  linear_combination -(1 / 8) * h + (1 / 8) * h' + ((1 / 2 * S.gu p * S.ga 0 p * (S.La 0 p - 2 * S.si p) + 1 / 2 * S.gu p * (S.Xi p * dk hΩ 0 (dk hΩ 0 S.X) p - S.La 0 p ^ 2 + 2 * S.si p ^ 2) + 1 / 2 * S.gu p * (S.La 0 p - 2 * S.si p) * (S.La 0 p - 4 * S.si p) - 1 / 2 * S.gu p * (S.La 0 p - 2 * S.si p) ^ 2 - 1 / 2 * S.gv2 p) - 1 / 2 * S.gu p * Ph hΩ S.Km S.Av 0 0 p) * e1
end ein
end Sol
end Sm
end Ring5
