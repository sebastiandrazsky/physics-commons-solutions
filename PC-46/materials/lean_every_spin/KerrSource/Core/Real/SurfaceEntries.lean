import KerrSource.Core.Real.FieldsOnSurface
import KerrSource.Core.Equation.CoreNorm

/-! # The entries of the rows on `S`: finiteness, values, conjugation -/

open Polynomial Set
open Filter Topology
open scoped ENNReal NNReal ContDiff

namespace KerrPerfectFluid

variable [Spin]

namespace ExA

namespace RV

noncomputable section

open ModeAlg (rL rL_def rL_et rL_ze)

/-! ## `V` -/

theorem vD (F : Mu Fld) : mc V F = K0 ze * mc Dz F := by
  ext k : 1; rw [coeff_mc, PowerSeries.coeff_C_mul, coeff_mc, Ids.V_eq]
theorem vbD (F : Mu Fld) : mc Vb F = K0 et * mc Dn F := by
  ext k : 1; rw [coeff_mc, PowerSeries.coeff_C_mul, coeff_mc, Ids.Vb_eq]
theorem mV_add (F G : Mu Fld) : mc V (F + G) = mc V F + mc V G := by ext k : 1; simp only [coeff_mc, map_add]
theorem mV_sub (F G : Mu Fld) : mc V (F - G) = mc V F - mc V G := by ext k : 1; simp only [coeff_mc, map_sub]
theorem mV_cF (c : ℝ) (F : Mu Fld) : mc V (cF c * F) = cF c * mc V F := by
  ext k : 1; rw [coeff_mc, Ids.coeff_cF, Ids.coeff_cF, coeff_mc, ExA.D_alg]
theorem mV_c (c : ℝ) : mc V (cF c) = 0 := by
  rw [cF, Ids.mcK, Ids.V_eq, Ids.Dz_alg, mul_zero]; exact map_zero _
theorem mV_mu (F : Mu Fld) : mc V (mu * F) = mu * mc V F := by
  ext k : 1
  rw [coeff_mc, mu]
  rcases k with _ | k
  · rw [PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_zero_X_mul, map_zero]
  · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul, coeff_mc]
theorem mV_eps (F : Mu Fld) : mc V (eps * F) = eps * mc V F := by
  have e : ∀ G : Mu Fld, (eps : Mu Fld) * G = mu * (mu * (cF (5 / 8) * G - cF (5 / 16) * (mu * (mu * G)))) := fun G => by
    rw [show (eps : Mu Fld) = mu ^ 2 * (cF (5 / 8) - cF (5 / 16) * mu ^ 2) from rfl]; ring
  rw [e, e, mV_mu, mV_mu, mV_sub, mV_cF, mV_cF, mV_mu, mV_mu]
theorem mV_rh : mc V (K0 rhF) = K0 rhF := by rw [Ids.mcK, Ids.V_eq, Ids.Dz_rh]; rfl
theorem mV_rh2 : mc V (K0 rhF ^ 2) = cF 2 * K0 rhF ^ 2 := by
  have h := Ids.V_rh (K0 rhF)
  rw [mV_rh] at h
  rw [sq, h, cF_eq, map_ofNat]; ring
theorem mV_be1 : mc V be1 = cF (3 / 4) * K0 rhF - cF (1 / 2) * K0 rhF ^ 2 := by
  rw [be1, mV_sub, mV_cF, mV_cF, mV_rh, mV_rh2, ← mul_assoc, cF_eq, cF_eq, cF_eq, cF_eq, ← map_mul]; norm_num
theorem mV_U1 : mc V U1F = cF (9 / 10) * K0 rhF - cF (9 / 10) * K0 rhF ^ 2 := by
  rw [U1F, mV_sub, mV_sub, mV_cF, mV_cF, mV_c, mV_rh, mV_rh2, ← mul_assoc, cF_eq, cF_eq, cF_eq, ← map_mul, sub_zero]; norm_num

/-- `(ζ - η)(b_h + ρ∂_ρ b_h)`. -/
theorem bhh_rad (w : St) : (K0 ze - K0 et) * (w.bhh + mc V w.bhh + mc Vb w.bhh) =
    K0 ze * mc Dz (K0 ze * w.hz) - K0 et * mc Dn (K0 et * w.hn) := by
  have cb : ∀ k, PowerSeries.coeff k w.bhh = dv (et * aeval (et ^ 2) (PowerSeries.coeff k w.hh) - ze * aeval (ze ^ 2) (PowerSeries.coeff k w.hh)) :=
    fun k => by rw [St.bhh, coeff_mc, map_sub, Ids.coeff_K0, Ids.coeff_K0, St.hn, St.hz, coeff_mc, coeff_mc]
  ext k : 1
  have e1 : PowerSeries.coeff k (mc Dz (K0 ze * w.hz)) = Dz (ze * aeval (ze ^ 2) (PowerSeries.coeff k w.hh)) := by
    rw [coeff_mc, Ids.coeff_K0, St.hz, coeff_mc]
  have e2 : PowerSeries.coeff k (mc Dn (K0 et * w.hn)) = Dn (et * aeval (et ^ 2) (PowerSeries.coeff k w.hh)) := by
    rw [coeff_mc, Ids.coeff_K0, St.hn, coeff_mc]
  rw [sub_mul, map_sub, map_sub, Ids.coeff_K0, Ids.coeff_K0, Ids.coeff_K0, Ids.coeff_K0, e1, e2, map_add, map_add, coeff_mc, coeff_mc, cb,
    Ids.V_eq, Ids.Vb_eq]
  set p := PowerSeries.coeff k w.hh
  have H := (Ids.hK p).2.1
  set z : Fld := aeval (ze ^ 2) p with hz
  set n : Fld := aeval (et ^ 2) p with hn
  set b := dv (et * n - ze * z)
  have z0 : Dn z = 0 := Ids.Dn_z p
  have n0 : Dz n = 0 := Ids.Dz_n p
  have a1 := congrArg Dz H
  have a2 := congrArg Dn H
  rw [Ids.Dz_mul, map_sub, map_sub, Ids.Dz_et, Ids.Dz_ze, Ids.Dz_mul et n, Ids.Dz_et, n0] at a1
  rw [Ids.Dn_mul, map_sub, map_sub, Ids.Dn_et, Ids.Dn_ze, Ids.Dn_mul ze z, Ids.Dn_ze, z0] at a2
  linear_combination (-ze) * a1 - et * a2

/-! ## Membership -/

section

variable {w : St} {Z ν r : ℝ} {B0 : ℝ≥0} (hB : Bds w Z ν r B0)
include hB

theorem to4 {F : Mu Fld} (hF : F ∈ SA (ra6 hB)) : F ∈ SA (ra4 hB.ν0 hB.ν1) :=
  mem_mono (ra6 hB) _ (by norm_num) (by linarith [hB.hZ]) le_rfl hF
theorem hz4 : w.hz ∈ SA (ra4 hB.ν0 hB.ν1) := to4 hB (hz6 hB)
theorem hn4 : w.hn ∈ SA (ra4 hB.ν0 hB.ν1) := to4 hB (hn6 hB)
theorem bS4 : w.bS ∈ SA (ra4 hB.ν0 hB.ν1) := (bs4 hB).2.1
theorem hs4 : w.hs ∈ SA (ra4 hB.ν0 hB.ν1) := hs_mem3 _ (by norm_num) (bS4 hB)
theorem to54 {F : Mu Fld} (hF : F ∈ SA (ra5 hB.ν0 hB.ν1)) : F ∈ SA (ra4 hB.ν0 hB.ν1) :=
  mem_mono (ra5 hB.ν0 hB.ν1) _ (by norm_num) (by norm_num) le_rfl hF
theorem ba_mem : w.ba.All (· ∈ SA (ra4 hB.ν0 hB.ν1)) := by
  have o : ∀ G : Fld, (1 : Mu Fld) - K0 G ∈ SA (ra4 hB.ν0 hB.ν1) := fun G => sub_mem (one_mem _) (mem_K0 _ _)
  exact ⟨mem_K0 _ _, mem_K0 _ _,
    add_mem (add_mem (add_mem (mem_cF _ _) (mul_mem (mem_cF _ _) (mem_K0 _ _))) (hz4 hB)) (hs4 hB),
    add_mem (add_mem (add_mem (mem_cF _ _) (mul_mem (mem_cF _ _) (mem_K0 _ _))) (hn4 hB)) (mul_mem (mem_K0 _ _) (hs4 hB)),
    add_mem (add_mem (sub_mem (mem_cF _ _) (mul_mem (mem_cF _ _) (mem_K0 _ _))) (to54 hB (Dzz5 hB))) (mul_mem (o _) (bS4 hB)),
    add_mem (add_mem (sub_mem (mem_cF _ _) (mul_mem (mem_cF _ _) (mem_K0 _ _))) (to54 hB (Dnn5 hB))) (mul_mem (o _) (bS4 hB)),
    to4 hB (fin6 hB hB.b.2), (bhh4 hB).1.1, add_mem (bhh4 hB).2.1 (bS4 hB), (uu4 hB).1.1, (uu4 hB).2.1,
    add_mem (to54 hB (kah5 hB)) (to4 hB (fin6 hB hB.i.2.2.2.1)), (al4 hB).1.1, (al4 hB).2.1, to4 hB (fin6 hB hB.b.1),
    mem_cM _ (hB.th.trans_lt ENNReal.coe_lt_top)⟩

end

end

end RV

end ExA

end KerrPerfectFluid
