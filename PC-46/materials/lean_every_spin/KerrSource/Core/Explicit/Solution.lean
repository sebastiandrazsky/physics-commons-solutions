import KerrSource.Core.Setup.Path
import KerrSource.Core.Estimate.Identities
import KerrSource.Core.Explicit.Entries
import KerrSource.Analysis.Profile
import KerrSource.Analysis.Radial

/-! # The explicit solution at `μ = 0` (Theorem 5.2 of the written proof) -/

open Polynomial Set
open scoped ENNReal NNReal

namespace KerrPerfectFluid

variable [Spin]

namespace ExA

noncomputable section

/- `rF` (a field that depends on `ρ` only, `Σ c_i ρ^i`) is defined in `KerrSource/Core/Explicit/Profile.lean`. -/

namespace BaseA

local notation "Al" => algebraMap ℝ Fld

local macro "kk" : tactic => `(tactic| (simp only [K0, cF, map_sub, map_add, map_mul, map_neg, map_pow, map_one, map_zero, map_ofNat, C_alg]; algebra))

theorem Ra.zero : Ra 0 0 := (map_zero (algebraMap ℝ Fld)) ▸ Ra.al 0
theorem La_r (n : ℕ) {F F1 F2 : Fld} (h : Ra F F1) (h' : Ra F1 F2) : La n F = 4 * (rhF * F2) + Al (2 * n) * F1 := by
  have := La_w n h h' Ra.zero Ra.zero
  simpa using this
theorem VS_z : VS 0 := VS_of fun _ _ _ φ _ => map_zero φ
theorem VS_K {E : Mu Fld} {F : Fld} (h : E = K0 F) (hF : VS F) : VS (PowerSeries.coeff 0 E) := by
  rwa [h, PowerSeries.coeff_zero_C]
theorem lam_facts {t : ℝ} (ht : Analytic.IsT1 t) : Analytic.lam t ≠ 0 ∧ Analytic.lam t * Analytic.Amp t = Spin.j * (5 / 2) ∧ Analytic.lam t ^ 2 = 4 * t := by
  have h : 0 < Analytic.lam t := mul_pos two_pos (Real.sqrt_pos.2 ht.1)
  refine ⟨h.ne', ?_, Analytic.Profile_lam_sq ht⟩
  unfold Analytic.Amp; field_simp
theorem cf_al (c d e : ℝ) {F : Fld} (hr : ∀ a b, a ≠ b → cf F.1 a b = 0) (a b : ℕ) (hab : a ≠ b) :
    cf (Al c * F + Al d * rhF - Al e).1 a b = 0 := by
  rw [← Algebra.smul_def, ← Algebra.smul_def]
  show cf (c • F.1 + d • (ze.1 * et.1) - algebraMap ℝ FR e) a b = 0
  rw [ModeAlg.cf_sub, cf_add, cf_smul, cf_smul, hr a b hab, ModeAlg.cf_ze_mul, ModeAlg.cf_et, ModeAlg.cf_alg]
  split_ifs <;> first | omega | simp

variable {t : ℝ} (b : Base t)

theorem row2 : (b.st.ia t).lead (K0 rhF) 2 = 0 := by
  show mc (La 4) b.st.bb + 6 * K0 rhF - 6 = 0
  have h1 : Ra (Al (3 / 4) * rhF - Al (1 / 4) * (rhF * rhF) + Al b.h1 + Al b.h3 * rhF) (Al (3 / 4) - Al (1 / 2) * rhF + Al b.h3) :=
    ((((Ra.rh.sm _).sub ((Ra.rh.mul Ra.rh).sm _)).add (Ra.al _)).add (Ra.rh.sm _)).cong (by algebra)
  have h2 : Ra (Al (3 / 4) - Al (1 / 2) * rhF + Al b.h3) (-Al (1 / 2)) :=
    (((Ra.al _).sub (Ra.rh.sm _)).add (Ra.al _)).cong (by algebra)
  have e : La 4 (Al (3 / 4) * rhF - Al (1 / 4) * (rhF * rhF) + Al b.h1 + Al b.h3 * rhF + Al b.h3 * (ze ^ 2 + et ^ 2)) = 6 - 6 * rhF := by
    rw [La_w 4 h1 h2 (Ra.al _) Ra.zero]; push_cast; algebra
  rw [st_bb, Ids.mcK, e]; kk
theorem row3 : (b.st.ia t).lead (K0 rhF) 3 = 0 := by
  show 2 * mc (La 2) b.st.kk + 8 * K0 rhF - 6 = 0
  have h1 : Ra (Al (3 / 4) * rhF - Al (1 / 4) * (rhF * rhF) + Al b.h1) (Al (3 / 4) - Al (1 / 2) * rhF) :=
    (((Ra.rh.sm _).sub ((Ra.rh.mul Ra.rh).sm _)).add (Ra.al _)).cong (by algebra)
  have h2 : Ra (Al (3 / 4) - Al (1 / 2) * rhF) (-Al (1 / 2)) := ((Ra.al _).sub (Ra.rh.sm _)).cong (by algebra)
  have e : La 2 (Al (3 / 4) * rhF - Al (1 / 4) * (rhF * rhF) + Al b.h1 + Al (3 / 2 * b.h3) * (ze ^ 2 + et ^ 2)) = 3 - 4 * rhF := by
    rw [La_w 2 h1 h2 (Ra.al _) Ra.zero]; push_cast; algebra
  rw [st_kk, Ids.mcK, e]; kk
theorem row4 {g0 a a1 a2 c c1 c2 : Fld} (hch : b.ch = Al (Analytic.Amp t) * g0) (hv : b.v = a + c * (ze ^ 2 + et ^ 2))
    (hA : Analytic.lam t * Analytic.Amp t = Spin.j * (5 / 2)) (h1 : Ra a a1) (h2 : Ra a1 a2) (h3 : Ra c c1) (h4 : Ra c1 c2)
    (e1 : 4 * (rhF * a2) + Al 6 * a1 - Al 4 * c = Al (75 / 2 * Spin.j ^ 2) * (rhF * g0) - Al (27 / 5) - Al (117 / 5) * rhF + Al (181 / 10) * (rhF * rhF))
    (e2 : 4 * (rhF * c2) + Al 14 * c1 = -(Al (75 / 4 * Spin.j ^ 2) * g0)) : (b.st.ia t).lead (K0 rhF) 4 = 0 := by
  show mc (La 3) b.st.uu - 12 * (b.st.ia t).Q + gM b.st.bb U0F - 6 * b.st.kk + algebraMap ℝ (Mu Fld) (27 / 5)
    + algebraMap ℝ (Mu Fld) (132 / 5) * K0 rhF - algebraMap ℝ (Mu Fld) (93 / 5) * K0 rhF ^ 2 = 0
  have k1 : Ra (Al (3 / 4) * rhF - Al (1 / 4) * (rhF * rhF) + Al b.h1 + Al b.h3 * rhF) (Al (3 / 4) - Al (1 / 2) * rhF + Al b.h3) :=
    ((((Ra.rh.sm _).sub ((Ra.rh.mul Ra.rh).sm _)).add (Ra.al _)).add (Ra.rh.sm _)).cong (by algebra)
  have u1 : Ra (a + Al b.h1 * rhF) (a1 + Al b.h1) := (h1.add (Ra.rh.sm _)).cong (by ring)
  have u2 : Ra (a1 + Al b.h1) a2 := (h2.add (Ra.al _)).cong (by ring)
  have u3 : Ra (c + Al (b.h3 / 2) * rhF) (c1 + Al (b.h3 / 2)) := (h3.add (Ra.rh.sm _)).cong (by ring)
  have u4 : Ra (c1 + Al (b.h3 / 2)) c2 := (h4.add (Ra.al _)).cong (by ring)
  have e : La 3 (a + Al b.h1 * rhF + (c + Al (b.h3 / 2) * rhF) * (ze ^ 2 + et ^ 2)) =
      (Al (75 / 2 * Spin.j ^ 2) * (rhF * g0) - Al (27 / 5) - Al (117 / 5) * rhF + Al (181 / 10) * (rhF * rhF)) + Al (6 * b.h1) - Al (2 * b.h3) * rhF
        + (-(Al (75 / 4 * Spin.j ^ 2) * g0) + Al (7 * b.h3)) * (ze ^ 2 + et ^ 2) := by
    rw [La_w 3 u1 u2 u3 u4, ← e1, ← e2]; push_cast; algebra
  have hA2 : Analytic.lam t ^ 2 * Analytic.Amp t * Analytic.Amp t = 25 / 4 * Spin.j ^ 2 := by
    linear_combination (Analytic.lam t * Analytic.Amp t + Spin.j * (5 / 2)) * hA
  have hQ : Al (Analytic.lam t ^ 2 * Analytic.Amp t) * (yF * b.ch) = Al (25 / 4 * Spin.j ^ 2) * (yF * g0) := by
    rw [hch, ← hA2, map_mul Al (Analytic.lam t ^ 2 * Analytic.Amp t)]; ring
  have hy : yF = Al (1 / 2) * rhF - Al (1 / 4) * (ze ^ 2 + et ^ 2) := by rw [yF, rhF]; algebra
  rw [st_uu b hv, Ids.mcK, e, st_Q, hQ, hy, st_bb, gM_U0, Dz_w k1 (Ra.al _), Dn_w k1 (Ra.al _), st_kk, rhF]; kk

theorem VS_add {F G : Fld} (hF : VS F) (hG : VS G) : VS (F + G) := fun d => by
  show rS (F.1 + G.1) d = 0
  rw [Fields.rS_add F.2 G.2, hF d, hG d, add_zero]

/-! ### The rows on `S` -/

theorem st_rr : b.st.rr = K0 (Al (1 - Spin.j ^ 2 / 4) + Al (Spin.j ^ 2 / 8) * (ze ^ 2 + et ^ 2) + Al b.h1 + Al (b.h3 / 2) * (ze ^ 2 + et ^ 2)) := by
  show cF (1 - Spin.j ^ 2 / 4) + cF (Spin.j ^ 2 / 8) * (K0 (et ^ 2) + K0 (ze ^ 2)) + cF (b.h1) + cF (b.h3 / 2) * (K0 (et ^ 2) + K0 (ze ^ 2)) = _
  kk
theorem bdy0 : b.st.ba.lead 0 = K0 0 := by
  show 2 * b.st.rr - (cF (3 / 4) + cF (1 / 4) * K0 (et ^ 2) + b.st.hz + b.st.hs)
    - (cF (3 / 4) + cF (1 / 4) * K0 (ze ^ 2) + b.st.hn + K0 (ze ^ 2) * b.st.hs)
    + algebraMap ℝ (Mu Fld) (Spin.j ^ 2 - 1) * (algebraMap ℝ (Mu Fld) (1 / 4) * (2 - K0 (et ^ 2) - K0 (ze ^ 2))) = _
  rw [st_hz, st_hn, st_hs, st_rr]; kk
theorem bdy5 : b.st.ba.lead 5 = K0 0 := by
  show 2 * (b.st.kah + 0) - (cF (3 / 4) - cF (1 / 4) * K0 (et ^ 2) + mc Dz (K0 ze * b.st.hz) + (1 - K0 (et ^ 2)) * b.st.bS)
    - (cF (3 / 4) - cF (1 / 4) * K0 (ze ^ 2) + mc Dn (K0 et * b.st.hn) + (1 - K0 (ze ^ 2)) * b.st.bS) + algebraMap ℝ (Mu Fld) (3 / 2)
    - algebraMap ℝ (Mu Fld) (1 / 4) * (K0 (et ^ 2) + K0 (ze ^ 2)) = _
  rw [Dz_hz, Dn_hn, st_bS, st_kah]; kk
theorem bdy3 {u : Fld} (hu : b.st.uu = K0 u) : b.st.ba.lead 3 = K0 (2 * u
    - 2 * (Al (1 - Spin.j ^ 2 / 4) + Al (Spin.j ^ 2 / 8) * (ze ^ 2 + et ^ 2) + Al b.h1 + Al (b.h3 / 2) * (ze ^ 2 + et ^ 2)) - Al (1 / 3) - Al (1 / 2) * (ze ^ 2 + et ^ 2)
    - Al (Spin.j ^ 2 - 1) * (Al (1 / 2) * (ze ^ 2 + et ^ 2 + 2))) := by
  show 2 * b.st.uu - 2 * b.st.rr - algebraMap ℝ (Mu Fld) (1 / 3) - algebraMap ℝ (Mu Fld) (1 / 2) * (K0 (et ^ 2) + K0 (ze ^ 2))
    - algebraMap ℝ (Mu Fld) (Spin.j ^ 2 - 1) * (algebraMap ℝ (Mu Fld) (1 / 2) * (K0 (et ^ 2) + K0 (ze ^ 2) + 2)) = _
  rw [hu, st_rr]; kk
theorem bdy4 {u : Fld} (hu : b.st.uu = K0 u) : b.st.ba.lead 4 = K0 (2 * V u + 4 * u
    - (Al (1 - Spin.j ^ 2 / 4) + Al (Spin.j ^ 2 / 8) * (ze ^ 2 + et ^ 2) + Al b.h1 + Al (b.h3 / 2) * (ze ^ 2 + et ^ 2))
    - (Al (3 / 4) + Al (1 / 4) * ze ^ 2 + (Al b.h1 + Al b.h3 * et ^ 2)) - (Al (3 / 4) - Al (1 / 4) * et ^ 2 + (Al b.h1 + Al (3 * b.h3) * ze ^ 2))
    - Al (1 / 6) + Al (1 / 4) * et ^ 2 - Al (3 / 4) * ze ^ 2 + Al (Spin.j ^ 2 - 1) * (Al (1 / 2) * (et ^ 2 - 2 * ze ^ 2 - 1))) := by
  show 2 * mc V b.st.uu + 4 * b.st.uu - b.st.rr - (cF (3 / 4) + cF (1 / 4) * K0 (ze ^ 2) + b.st.hn + K0 (ze ^ 2) * b.st.hs)
    - (cF (3 / 4) - cF (1 / 4) * K0 (et ^ 2) + mc Dz (K0 ze * b.st.hz) + (1 - K0 (et ^ 2)) * b.st.bS) - algebraMap ℝ (Mu Fld) (1 / 6)
    + algebraMap ℝ (Mu Fld) (1 / 4) * K0 (et ^ 2) - algebraMap ℝ (Mu Fld) (3 / 4) * K0 (ze ^ 2)
    + algebraMap ℝ (Mu Fld) (Spin.j ^ 2 - 1) * (algebraMap ℝ (Mu Fld) (1 / 2) * (K0 (et ^ 2) - 2 * K0 (ze ^ 2) - 1)) = _
  rw [hu, st_rr, Dz_hz, st_hn, st_hs, st_bS, Ids.mcK]; kk
theorem bdy6 {u : Fld} (hu : b.st.uu = K0 u) : b.st.ba.lead 6 = K0 (Al (5 / 4) * (Al b.th - u)
    - Al (1 / 4) * (2 - et ^ 2 - ze ^ 2) * Al b.X0 ^ 2) := by
  show algebraMap ℝ (Mu Fld) (5 / 4) * (cM (K0 b.th) - b.st.uu)
    - algebraMap ℝ (Mu Fld) (1 / 4) * (2 - K0 (et ^ 2) - K0 (ze ^ 2)) * cF b.X0 ^ 2 = _
  rw [hu, cM, mc_K0 _ (map_zero _)]
  simp only [K0, cF, map_sub, map_mul, map_pow, map_ofNat, C_alg]

end BaseA

/-- `α₀ = 12 λ⁻¹ (…)`: the row `Lap₅ α₀ = 12 λ χ₀` with `α₀ = -2 j`, `V α₀ = 3 j` on `S`. `χ₀ = A G`. -/
theorem al_exists {t : ℝ} (ht : Analytic.IsT1 t) (ch : Fld) (hr : ∀ a b, a ≠ b → cf ch.1 a b = 0)
    (hv : ∀ ρ, ∑' a, cf ch.1 a a * ρ ^ a = Analytic.Amp t * Analytic.G t ρ) : ∃ al : Fld, (∀ a b, a ≠ b → cf al.1 a b = 0) ∧
      La 5 al = (12 * Analytic.lam t) • ch ∧ VS (al + algebraMap ℝ Fld (2 * Spin.j)) ∧ VS (V al - algebraMap ℝ Fld (3 * Spin.j)) := by
  obtain ⟨g0, g1, g2, g3, h, hch⟩ := BaseA.prof ht ch hr hv
  obtain ⟨l0, lA, l2⟩ := BaseA.lam_facts ht
  have t0 := ht.1.ne'
  have hs : algebraMap ℝ Fld (-(12 / Analytic.lam t)) * ch = algebraMap ℝ Fld (-(30 * Spin.j / (4 * t))) * g0 := by
    rw [hch, ← mul_assoc, ← map_mul]; congr 2
    rw [← l2]; field_simp; linear_combination (-12 : ℝ) * lA
  have r1 : BaseA.Ra (algebraMap ℝ Fld (-(12 / Analytic.lam t)) * ch + algebraMap ℝ Fld (3 * Spin.j) * rhF - algebraMap ℝ Fld (5 * Spin.j))
      (algebraMap ℝ Fld (-(30 * Spin.j / (4 * t))) * g1 + algebraMap ℝ Fld (3 * Spin.j)) := by
    rw [hs]; exact (((h.r0.sm _).add (BaseA.Ra.rh.sm _)).sub (BaseA.Ra.al _)).cong (by ring)
  have r2 : BaseA.Ra (algebraMap ℝ Fld (-(30 * Spin.j / (4 * t))) * g1 + algebraMap ℝ Fld (3 * Spin.j)) (algebraMap ℝ Fld (-(30 * Spin.j / (4 * t))) * g2) :=
    ((h.r1.sm _).add (BaseA.Ra.al _)).cong (by ring)
  refine ⟨_, BaseA.cf_al (-(12 / Analytic.lam t)) (3 * Spin.j) (5 * Spin.j) hr, ?_, BaseA.VS_of fun B _ _ φ hφ => ?_, BaseA.VS_of fun B _ _ φ hφ => ?_⟩
  · have e := h.e0
    rw [BaseA.La_r 5 r1 r2, hch, Algebra.smul_def, ← mul_assoc (algebraMap ℝ Fld (12 * Analytic.lam t)), ← map_mul,
      show 12 * Analytic.lam t * Analytic.Amp t = 30 * Spin.j by linear_combination 12 * lA,
      show -(30 * Spin.j / (4 * t)) = -(15 / 2 * Spin.j) * (1 / t) by field_simp; ring]
    push_cast
    linear_combination (norm := algebra) algebraMap ℝ Fld (-30 * Spin.j) * e
  · obtain ⟨p0, p1, p2⟩ := h.val φ hφ
    rw [hs]
    simp only [map_sub, map_mul φ, map_add, AlgHom.commutes, hφ, p0]; algebra
  · obtain ⟨p0, p1, p2⟩ := h.val φ hφ
    rw [Ids.V_eq, r1.z, ← mul_assoc]
    show φ (rhF * _ - _) = 0
    simp only [map_sub, map_mul φ, map_add, AlgHom.commutes, hφ, p1]; algebra
/-- `v₀`, `h`, `ϑ₀`, `X₀`: the remaining rows. -/
theorem v_exists {t : ℝ} (ht : Analytic.IsT1 t) (ch al : Fld) (hr : ∀ a b, a ≠ b → cf ch.1 a b = 0)
    (hv : ∀ ρ, ∑' a, cf ch.1 a a * ρ ^ a = Analytic.Amp t * Analytic.G t ρ) : ∃ (v : Fld) (h1 h3 th X0 : ℝ), 0 < X0 ∧ Sym v ∧
      ∀ b : Base t, b.ch = ch → b.al = al → b.v = v → b.h1 = h1 → b.h3 = h3 → b.th = th → b.X0 = X0 →
        (∀ i : Fin 5, 2 ≤ i.1 → (b.st.ia t).lead (K0 rhF) i = 0) ∧
        ∀ i : Fin 7, i ≠ 1 → i ≠ 2 → VS (PowerSeries.coeff 0 (b.st.ba.lead i)) := by
  obtain ⟨g0, g1, g2, g3, h, hch⟩ := BaseA.prof ht ch hr hv
  obtain ⟨-, lA, -⟩ := BaseA.lam_facts ht
  have hκ : 1 / t < 36 / 175 := by
    have := (Analytic.t1_facts'.2 t ht).1
    rw [div_lt_iff₀ ht.1]; linarith
  obtain ⟨κ, hk⟩ : ∃ κ, κ = 1 / t := ⟨_, rfl⟩
  rw [← hk] at h hκ
  obtain ⟨a, a1, a2, c, c1, c2, ⟨r1, r2, r3, r4⟩, e1, e2, hs⟩ := BaseA.vdata h
  obtain ⟨h3, hh3⟩ : ∃ h3, h3 = -(Spin.j ^ 2 * (25 / 4 * κ - 15 / 28)) := ⟨_, rfl⟩
  obtain ⟨h1, hh1⟩ : ∃ h1, h1 = -(2 / 3 * (Spin.j ^ 2 * BaseA.a1c κ)) - 3251 / 2100 * Spin.j ^ 2 + 198 / 175 := ⟨_, rfl⟩
  have hX : 0 < 5 / 8 * (4 * h3 + 3 * Spin.j ^ 2) := by
    have := mul_pos (pow_pos Spin.pos 2) (show 0 < 45 / 14 - 125 / 8 * κ by linarith)
    rw [hh3]; linarith
  refine ⟨a + c * (ze ^ 2 + et ^ 2), h1, h3, h1 + h3 + Spin.j ^ 2 + 2 / 3, Real.sqrt (5 / 8 * (4 * h3 + 3 * Spin.j ^ 2)), Real.sqrt_pos.2 hX, BaseA.sym_w r1 r3,
    fun b ec _ ev eh1 eh3 eth eX => ⟨fun i hi => ?_, fun i i1 i2 => ?_⟩⟩
  · have : i = 2 ∨ i = 3 ∨ i = 4 := by omega
    rcases this with rfl | rfl | rfl
    · exact BaseA.row2 b
    · exact BaseA.row3 b
    · exact BaseA.row4 b (ec.trans hch) ev lA r1 r2 r3 r4 e1 e2
  · have hu := BaseA.st_uu b ev
    have hV := BaseA.V_w ((r1.add (BaseA.Ra.rh.sm b.h1))) (r3.add (BaseA.Ra.rh.sm (b.h3 / 2)))
    have : i = 0 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl
    · exact BaseA.VS_K (BaseA.bdy0 b) BaseA.VS_z
    · refine BaseA.VS_K (BaseA.bdy3 b hu) (BaseA.VS_of fun B _ _ φ hφ => ?_)
      obtain ⟨p1, p2, p3, p4⟩ := hs B φ hφ
      simp only [map_sub, map_mul φ, map_add, map_pow φ, map_ofNat, AlgHom.commutes, hφ, p1, p2]; algebra
    · refine BaseA.VS_K (BaseA.bdy4 b hu) (BaseA.VS_of fun B _ _ φ hφ => ?_)
      obtain ⟨p1, p2, p3, p4⟩ := hs B φ hφ
      rw [hV, eh1, eh3, hh1, hh3, BaseA.a1c]
      rw [BaseA.a1c] at p3
      simp only [map_sub, map_mul φ, map_add, map_pow φ, map_ofNat, map_one, AlgHom.commutes, hφ, p1, p2, p3, p4]; algebra
    · exact BaseA.VS_K (BaseA.bdy5 b) BaseA.VS_z
    · refine BaseA.VS_K (BaseA.bdy6 b hu) (BaseA.VS_of fun B _ _ φ hφ => ?_)
      obtain ⟨p1, p2, p3, p4⟩ := hs B φ hφ
      have hq : algebraMap ℝ B b.X0 ^ 2 = algebraMap ℝ B (5 / 8 * (4 * h3 + 3 * Spin.j ^ 2)) := by rw [← map_pow, eX, Real.sq_sqrt hX.le]
      simp only [map_sub, map_mul φ, map_add, map_pow φ, map_ofNat, AlgHom.commutes, hφ, p1, p2, hq, eh1, eh3, eth]; algebra
theorem base_exists {t : ℝ} (ht : Analytic.IsT1 t) : ∃ b : Base t, b.Lead := by
  obtain ⟨g, hg, hG, _⟩ := BaseA.g_ex ht
  obtain ⟨ch, hc⟩ : ∃ ch, ch = BaseA.R (fun i => Analytic.Amp t * g i) (hg.smul _) := ⟨_, rfl⟩
  have hcf : ∀ a b, cf ch.1 a b = if a = b then Analytic.Amp t * g a else 0 := fun a b => by
    rw [hc]; exact BaseA.cf_rF (fun i => Analytic.Amp t * g i) a b
  have hr : ∀ a b, a ≠ b → cf ch.1 a b = 0 := fun a b hab => by rw [hcf, ite_eq_right hab]
  have hv : ∀ ρ, ∑' a, cf ch.1 a a * ρ ^ a = Analytic.Amp t * Analytic.G t ρ := fun ρ => by
    rw [← hG, ExB.ev1, ← tsum_mul_left]
    exact tsum_congr fun a => by rw [hcf, ite_eq_left rfl, mul_assoc]
  obtain ⟨g0, g1, g2, g3, h, hch⟩ := BaseA.prof ht ch hr hv
  obtain ⟨-, lA, l2⟩ := BaseA.lam_facts ht
  obtain ⟨al, alr, alL, al1, al2⟩ := al_exists ht ch hr hv
  obtain ⟨v, h1, h3, th, X0, hX, hsv, H⟩ := v_exists ht ch al hr hv
  have hsa : Sym al := by
    refine ⟨fun a b => ?_, fun a b hab => alr a b ?_⟩
    · by_cases e : a = b
      · rw [e]
      · rw [alr a b e, alr b a (Ne.symm e)]
    · rintro rfl; rw [Nat.odd_iff] at hab; omega
  have rc : BaseA.Ra ch (algebraMap ℝ Fld (Analytic.Amp t) * g1) := hch ▸ h.r0.sm _
  have hS : VS ch ∧ VS (V ch) := by
    refine ⟨BaseA.VS_of fun B _ _ φ hφ => ?_, BaseA.VS_of fun B _ _ φ hφ => ?_⟩
    · rw [hch, map_mul, (h.val φ hφ).1, mul_zero]
    · rw [Ids.V_eq, rc.z, map_mul, map_mul, map_mul, (h.val φ hφ).2.1, mul_zero, mul_zero, mul_zero]
  have hL : La 5 ch = algebraMap ℝ Fld (Analytic.lam t ^ 2 * Analytic.Amp t) - algebraMap ℝ Fld (Analytic.lam t ^ 2) * ch := by
    have tk : algebraMap ℝ Fld t * algebraMap ℝ Fld (1 / t) = 1 := by rw [← map_mul, mul_one_div_cancel ht.1.ne', map_one]
    have e := h.e0
    rw [BaseA.La_r 5 rc (h.r1.sm _), l2, hch]
    generalize 1 / t = κ at tk e
    push_cast
    linear_combination (norm := algebra) algebraMap ℝ Fld (4 * t * Analytic.Amp t) * e
      - algebraMap ℝ Fld (4 * Analytic.Amp t) * (rhF * g2 + algebraMap ℝ Fld (5 / 2) * g1) * tk
  let b : Base t := ⟨ch, al, v, h1, h3, th, X0, hX, ⟨hc ▸ BaseA.R_sym _ _, hsa, hsv⟩, hr, hv, hS⟩
  obtain ⟨H1, H2⟩ := H b rfl rfl rfl rfl rfl rfl rfl
  refine ⟨b, ⟨fun i => ?_, fun i => ?_⟩⟩
  · have : i = 0 ∨ i = 1 ∨ 2 ≤ i.1 := by omega
    rcases this with rfl | rfl | hi
    · show mc (La 5) (K0 ch) + K0 ch * (b.st.ia t).L1 * (b.st.ia t).Lp - (b.st.ia t).Qp = 0
      rw [BaseA.st_L1, BaseA.st_Lp, BaseA.st_Qp, Ids.mcK, hL]
      simp only [K0, map_sub, map_mul, map_pow]; ring
    · show mc (La 5) (K0 al) - 12 * K0 ch * (b.st.ia t).L1 = 0
      rw [BaseA.st_L1, Ids.mcK, alL, Algebra.smul_def]
      simp only [K0, map_mul, map_ofNat]; ring
    · exact H1 i hi
  · by_cases i1 : i = 1
    · subst i1
      refine BaseA.VS_K (F := al + algebraMap ℝ Fld (2 * Spin.j)) ?_ al1
      show K0 al + 2 * algebraMap ℝ (Mu Fld) Spin.j = _
      simp only [K0, map_add, map_mul, map_ofNat, C_alg]
    · by_cases i2 : i = 2
      · subst i2
        refine BaseA.VS_K (F := (V al - algebraMap ℝ Fld (3 * Spin.j)) + (al + algebraMap ℝ Fld (2 * Spin.j)) + (al + algebraMap ℝ Fld (2 * Spin.j))) ?_
          (BaseA.VS_add (BaseA.VS_add al2 al1) al1)
        show mc V (K0 al) + 2 * K0 al + algebraMap ℝ (Mu Fld) Spin.j = _
        rw [Ids.mcK]; simp only [K0, map_add, map_sub, map_mul, map_ofNat, C_alg]; ring
      · exact H2 i i1 i2

/-- The constants and the explicit solution exist; see `fx_exists`. -/
theorem fx_exists' : Nonempty Fx := by
  obtain ⟨t, ht⟩ := Analytic.t1_facts'.1
  obtain ⟨b, hb⟩ := base_exists ht
  obtain ⟨_, _, _, _, _, ρs, hs, hc, hm, _⟩ := Analytic.profile_facts' ht
  have hM : 0 < Analytic.M t ρs := by
    obtain ⟨_, _, _, hG, _⟩ := Analytic.profile_facts' ht
    exact mul_pos (pow_pos hs.1 2) (hG ρs ⟨hs.1.le, hs.2⟩)
  have hA : 0 < Analytic.Amp t := by
    have := Real.sqrt_pos.2 ht.1
    unfold Analytic.Amp Analytic.lam; positivity
  set S := 1 + ∑' a : ℕ, |cf b.ch.1 a a| * 6 ^ a with hS
  have S1 : 1 ≤ S := le_add_of_nonneg_right (tsum_nonneg fun a => by positivity)
  set c := Analytic.Amp t * Analytic.M t ρs / 8 with hc'
  have c0 : 0 < c := by positivity
  have k0 : 0 < c / S := div_pos c0 (by linarith)
  refine ⟨⟨t, ρs, min (1 / 4) (c / S), b, ht, hs, (hc ρs hs).2 rfl, hm, hb, lt_min (by norm_num) k0, min_le_left _ _, ?_⟩⟩
  have h1 := min_le_left (1 / 4 : ℝ) (c / S)
  have h2 := min_le_right (1 / 4 : ℝ) (c / S)
  have h3 : 0 < min (1 / 4 : ℝ) (c / S) := lt_min (by norm_num) k0
  calc _ ≤ (c / S) * S := mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)
    _ = c := div_mul_cancel₀ _ (by linarith)

end

end ExA

end KerrPerfectFluid
