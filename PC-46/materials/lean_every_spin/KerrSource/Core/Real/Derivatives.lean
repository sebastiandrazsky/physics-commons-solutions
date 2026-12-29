import KerrSource.Core.Real.Finiteness
import KerrSource.Core.Real.InteriorRows

/-! # Values and derivatives at a point -/

open Polynomial Set
open Filter Topology
open scoped ENNReal NNReal ContDiff

namespace KerrPerfectFluid

variable [Spin]

namespace ExA

namespace RV

noncomputable section

/-! ## The point `ζ = z + i ϖ` -/

abbrev zc (p : Pt) : ℂ := (starRingEnd ℂ) (zt p)
theorem zt_mul {p : Pt} (h : 0 ≤ p.1) : zt p * zc p = ((p.1 + p.2 ^ 2 : ℝ) : ℂ) := by
  rw [Complex.mul_conj, Complex.normSq_apply]
  simp only [zt]
  rw [Real.mul_self_sqrt h]; push_cast; ring
theorem zt_norm {p : Pt} (h : 0 ≤ p.1) (h' : p.1 + p.2 ^ 2 ≤ 1) : ‖zt p‖ ≤ 1 := by
  have h1 : ‖zt p‖ ^ 2 = p.1 + p.2 ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [zt]
    rw [Real.mul_self_sqrt h]; ring
  nlinarith [norm_nonneg (zt p)]
theorem zt_sub {p : Pt} : zc p - zt p = -(2 * Complex.I * Real.sqrt p.1) := by
  apply Complex.ext <;> simp [zt] <;> ring
theorem zt_sub_sq {p : Pt} (h : 0 ≤ p.1) : (zc p - zt p) ^ 2 = -4 * (p.1 : ℂ) := by
  have h1 : ((Real.sqrt p.1 : ℝ) : ℂ) ^ 2 = p.1 := by rw [← Complex.ofReal_pow, Real.sq_sqrt h]
  rw [zt_sub]
  linear_combination 4 * Complex.I ^ 2 * h1 + 4 * (p.1:ℂ) * Complex.I_sq

/-! ## Evaluation as a homomorphism -/

/-- `E` is a homomorphism on the fields of finite norm. -/
structure Ht {q Z ν : ℝ} (h : Ra q Z ν) (E : Mu Fld → ℂ) : Prop where
  ex : ∃ Φ : SA h →ₐ[ℝ] ℂ, ∀ F, Φ F = E F.1

section Ht

variable {q Z ν : ℝ} {h : Ra q Z ν} {E : Mu Fld → ℂ} (H : Ht h E) {F G : Mu Fld}
include H

theorem Ht.add (hF : F ∈ SA h) (hG : G ∈ SA h) : E (F + G) = E F + E G := by
  obtain ⟨Φ, e⟩ := H.ex
  rw [← e ⟨F, hF⟩, ← e ⟨G, hG⟩, ← map_add, e]; rfl
theorem Ht.mul (hF : F ∈ SA h) (hG : G ∈ SA h) : E (F * G) = E F * E G := by
  obtain ⟨Φ, e⟩ := H.ex
  rw [← e ⟨F, hF⟩, ← e ⟨G, hG⟩, ← map_mul, e]; rfl
theorem Ht.sub (hF : F ∈ SA h) (hG : G ∈ SA h) : E (F - G) = E F - E G := by
  obtain ⟨Φ, e⟩ := H.ex
  rw [← e ⟨F, hF⟩, ← e ⟨G, hG⟩, ← map_sub, e]; rfl
theorem Ht.pow (hF : F ∈ SA h) (n : ℕ) : E (F ^ n) = E F ^ n := by
  obtain ⟨Φ, e⟩ := H.ex
  rw [← e ⟨F, hF⟩, ← map_pow, e]; rfl
theorem Ht.cF (c : ℝ) : E (cF c) = c := by
  obtain ⟨Φ, e⟩ := H.ex
  have h1 := e ⟨_, mem_cF h c⟩
  rw [← h1, show (⟨ExA.cF c, mem_cF h c⟩ : SA h) = algebraMap ℝ (SA h) c from Subtype.ext (cF_eq c), AlgHom.commutes]; rfl
theorem Ht.one : E 1 = 1 := by
  have h1 := H.cF 1
  rwa [cF_eq, map_one, Complex.ofReal_one] at h1

end Ht

theorem ht_ce {q Z ν : ℝ} (h : Ra q Z ν) {μ : ℝ} (h0 : 0 ≤ μ) (hμ : μ ≤ ν) {z n : ℂ} (hz : ‖z‖ ≤ Z) (hn : ‖n‖ ≤ Z) (hzn : ‖z * n‖ ≤ q) :
    Ht h (ce μ z n) := ⟨(ce_hom h h0 hμ hz hn hzn).1⟩

theorem ce_K0 (μ : ℝ) (z n : ℂ) (G : Fld) (i j : ℕ) (hG : ∀ a b, cf G.1 a b = if a = i ∧ b = j then 1 else 0) :
    ce μ z n (K0 G) = z ^ i * n ^ j := by
  rw [ce, tsum_eq_single (0, i, j)]
  · simp [K0, hG]
  · rintro ⟨k, a, b⟩ hk
    dsimp only
    by_cases h0 : k = 0
    · subst h0
      have : ¬ (a = i ∧ b = j) := fun h => hk (by rw [h.1, h.2])
      simp [K0, hG, this]
    · have e : (PowerSeries.coeff k (K0 G)) = 0 := by simp [K0, PowerSeries.coeff_C, h0]
      simp [e, cf]
theorem ce_ze (μ : ℝ) (z n : ℂ) : ce μ z n (K0 ze) = z := by
  rw [ce_K0 μ z n ze 1 0 fun a b => by show cf zeR a b = _; rw [zeR, cf_mkF]]; simp
theorem ce_et (μ : ℝ) (z n : ℂ) : ce μ z n (K0 et) = n := by
  rw [ce_K0 μ z n et 0 1 fun a b => by show cf etR a b = _; rw [etR, cf_mkF]]; simp
theorem ce_cM (μ : ℝ) (z n : ℂ) (x : Mu ℝ) : ce μ z n (cM x) = ((∑' k : ℕ, μ ^ k * PowerSeries.coeff k x : ℝ) : ℂ) := by
  have hi : Function.Injective fun k : ℕ => (k, 0, 0) := fun a b h => by simpa using h
  have e : ∀ k a b, cf (PowerSeries.coeff k (cM x)).1 a b = if a = 0 ∧ b = 0 then PowerSeries.coeff k x else 0 := fun k a b => by
    rw [cM, coeff_mc, am_coe, cf]
    by_cases hb : b = 0 <;> by_cases ha : a = 0 <;> simp [PowerSeries.coeff_C, ha, hb]
  rw [ce, ← hi.tsum_eq]
  · rw [Complex.ofReal_tsum]
    refine tsum_congr fun k => ?_
    dsimp only
    rw [e]; simp
  · rintro ⟨k, a, b⟩ hk
    by_contra hc
    apply hk
    have : ¬ (a = 0 ∧ b = 0) := fun h => hc ⟨k, by rw [h.1, h.2]⟩
    simp [e, this]
theorem ce_mu (μ : ℝ) (z n : ℂ) : ce μ z n mu = μ := by
  have h1 : (mu : Mu Fld) = cM PowerSeries.X := by
    ext k : 1
    rw [mu, cM, coeff_mc, PowerSeries.coeff_X, PowerSeries.coeff_X]
    split <;> simp
  rw [h1, ce_cM, tsum_eq_single 1]
  · simp
  · intro k hk; simp [PowerSeries.coeff_X, hk]

/-- Exchange of `ζ`, `η` is complex conjugation. -/
theorem ce_conj {F G : Mu Fld} (h : Sw F G) (μ : ℝ) (z : ℂ) :
    (starRingEnd ℂ) (ce μ z ((starRingEnd ℂ) z) F) = ce μ z ((starRingEnd ℂ) z) G := by
  rw [ce, ce, Complex.conj_tsum]
  let σ : ℕ × ℕ × ℕ ≃ ℕ × ℕ × ℕ := (Equiv.refl ℕ).prodCongr (Equiv.prodComm ℕ ℕ)
  rw [← σ.tsum_eq (fun x : ℕ × ℕ × ℕ => ((μ ^ x.1 * cf (PowerSeries.coeff x.1 G).1 x.2.1 x.2.2 : ℝ) : ℂ) *
    (z ^ x.2.1 * (starRingEnd ℂ) z ^ x.2.2))]
  refine tsum_congr fun x => ?_
  obtain ⟨k, a, b⟩ := x
  show _ = ((μ ^ k * cf (PowerSeries.coeff k G).1 b a : ℝ) : ℂ) * (z ^ b * (starRingEnd ℂ) z ^ a)
  rw [← h k a b]
  simp only [map_mul, map_pow, Complex.conj_conj, Complex.conj_ofReal]
  ring

section scal

variable {q Z ν : ℝ} {h : Ra q Z ν} {μ : ℝ} {z n : ℂ} (H : Ht h (ce μ z n))
include H

theorem ce_eps : ce μ z n eps = (eμ μ : ℝ) := by
  have m2 := pow_mem (mem_mu h) 2
  have h1 : (eps : Mu Fld) = mu ^ 2 * (cF (5 / 8) - cF (5 / 16) * mu ^ 2) := rfl
  rw [h1, H.mul m2 (sub_mem (mem_cF h _) (mul_mem (mem_cF h _) m2)), H.sub (mem_cF h _) (mul_mem (mem_cF h _) m2),
    H.mul (mem_cF h _) m2, H.pow (mem_mu h), H.cF, H.cF, ce_mu, eμ]
  push_cast; ring
theorem ce_epr : ce μ z n epr = ((5 / 8 - 5 / 16 * μ ^ 2 : ℝ) : ℂ) := by
  have m2 := pow_mem (mem_mu h) 2
  have h1 : (epr : Mu Fld) = cF (5 / 8) - cF (5 / 16) * mu ^ 2 := rfl
  rw [h1, H.sub (mem_cF h _) (mul_mem (mem_cF h _) m2), H.mul (mem_cF h _) m2, H.pow (mem_mu h), H.cF, H.cF, ce_mu]
  push_cast; ring
theorem ce_cs : ce μ z n csM = ((1 - μ ^ 2 : ℝ) : ℂ) := by
  rw [csM, H.sub (one_mem _) (pow_mem (mem_mu h) 2), H.one, H.pow (mem_mu h), ce_mu]
  push_cast; ring
theorem ce_y : ce μ z n (K0 yF) = -1 / 4 * (z - n) ^ 2 := by
  have h1 : K0 yF = cF (-1 / 4) * (K0 ze - K0 et) ^ 2 := by
    rw [cF_mul, yF, K0, K0, ← map_sub, ← map_pow]
    ext k : 1
    rw [PowerSeries.coeff_smul, PowerSeries.coeff_C, PowerSeries.coeff_C]
    split <;> simp
  have h2 := sub_mem (mem_K0 h ze) (mem_K0 h et)
  rw [h1, H.mul (mem_cF h _) (pow_mem h2 2), H.pow h2, H.sub (mem_K0 h _) (mem_K0 h _), H.cF, ce_ze, ce_et]
  push_cast; ring
theorem ce_rh : ce μ z n (K0 rhF) = z * n := by
  have h1 : K0 rhF = K0 ze * K0 et := by rw [K0, K0, K0, ← map_mul]; rfl
  rw [h1, H.mul (mem_K0 h _) (mem_K0 h _), ce_ze, ce_et]

end scal

/-! ## Derivatives at a point -/

theorem congr_dy {f g : Pt → ℝ} {p : Pt} (h : f =ᶠ[𝓝 p] g) : dy f =ᶠ[𝓝 p] dy g :=
  (h.fderiv (𝕜 := ℝ)).mono fun x hx => by simp only [dy, hx]
theorem congr_dz {f g : Pt → ℝ} {p : Pt} (h : f =ᶠ[𝓝 p] g) : dz f =ᶠ[𝓝 p] dz g :=
  (h.fderiv (𝕜 := ℝ)).mono fun x hx => by simp only [dz, hx]
theorem congr_lap (n : ℝ) {f g : Pt → ℝ} {p : Pt} (h : f =ᶠ[𝓝 p] g) : Lap n f p = Lap n g p := by
  simp only [Lap, (congr_dz (congr_dz h)).eq_of_nhds, (congr_dy (congr_dy h)).eq_of_nhds, (congr_dy h).eq_of_nhds]

/-- `f` is the field `F` at the point `p`, with derivatives; `E` is the evaluation there. -/
structure At {q Z ν : ℝ} (h : Ra q Z ν) (E : Mu Fld → ℂ) (p : Pt) (f : Pt → ℝ) (F : Mu Fld) : Prop where
  m : F ∈ SA h ∧ mc Dz F ∈ SA h ∧ mc Dn F ∈ SA h ∧ mc dY F ∈ SA h
  v : (f p : ℂ) = E F
  y : (dy f p : ℂ) = E (mc dY F)
  z : (dz f p : ℂ) = E (mc Dz F) + E (mc Dn F)
  l : ∀ n : ℕ, (Lap n f p : ℂ) = E (mc (La n) F)
  d : E (mc Dz F) - E (mc Dn F) = (zc p - zt p) * E (mc dY F)

section At

variable {q Z ν : ℝ} {h : Ra q Z ν} {E : Mu Fld → ℂ} {p : Pt} {f g : Pt → ℝ} {F G : Mu Fld}

theorem At.congr (a : At h E p f F) (e : f =ᶠ[𝓝 p] g) : At h E p g F where
  m := a.m
  v := by rw [← e.eq_of_nhds]; exact a.v
  y := by rw [← (congr_dy e).eq_of_nhds]; exact a.y
  z := by rw [← (congr_dz e).eq_of_nhds]; exact a.z
  l n := by rw [← congr_lap n e]; exact a.l n
  d := a.d
theorem gM_mem (a : At h E p f F) (b : At h E p g G) : gM F G ∈ SA h :=
  mul_mem (mem_cF h _) (add_mem (mul_mem a.m.2.1 b.m.2.2.1) (mul_mem a.m.2.2.1 b.m.2.1))
theorem At.gdot (a : At h E p f F) (b : At h E p g G) (H : Ht h E) (hy : 0 ≤ p.1) : (gdot f g p : ℂ) = E (gM F G) := by
  have m1 := mul_mem a.m.2.1 b.m.2.2.1
  have m2 := mul_mem a.m.2.2.1 b.m.2.1
  rw [gM, H.mul (mem_cF h _) (add_mem m1 m2), H.add m1 m2, H.mul a.m.2.1 b.m.2.2.1, H.mul a.m.2.2.1 b.m.2.1, H.cF]
  unfold KerrPerfectFluid.gdot
  push_cast
  rw [a.y, b.y, a.z, b.z]
  have c := zt_sub_sq hy
  linear_combination (E (mc dY F) * E (mc dY G)) * c + (E (mc Dz G) - E (mc Dn G)) * a.d + (zc p - zt p) * E (mc dY F) * b.d

theorem At.Gy (a : At h E p f F) (H : Ht h E) (hy : 0 ≤ p.1) (hE : E (K0 yF) = p.1) : (Gyr f p : ℂ) = E (GyM F) := by
  have m1 := mem_K0 h yF
  have m2 := mul_mem (mul_mem m1 a.m.1) a.m.2.2.2
  have m3 := pow_mem a.m.1 2
  have m4 := gM_mem a a
  rw [GyM, H.add (add_mem (mul_mem m1 m4) (mul_mem (mem_cF h _) m2)) (mul_mem (mem_cF h _) m3),
    H.add (mul_mem m1 m4) (mul_mem (mem_cF h _) m2), H.mul m1 m4, H.mul (mem_cF h _) m2, H.mul (mul_mem m1 a.m.1) a.m.2.2.2,
    H.mul m1 a.m.1, H.mul (mem_cF h _) m3, H.pow a.m.1, H.cF, H.cF, ← a.gdot a H hy, hE, ← a.v, ← a.y, Gyr]
  push_cast; ring
/-- From `IsEv` and symmetry. -/
theorem At.of_ev {μ : ℝ} {a : ExB.Arr} (i : IsEv μ a F) (hs : Sw F F) (H : Ht h (ce μ (zt p) (zc p))) (hy : 0 ≤ p.1) (h1 : p.1 + p.2 ^ 2 ≤ 1)
    (m : F ∈ SA h ∧ mc Dz F ∈ SA h ∧ mc Dn F ∈ SA h ∧ mc dY F ∈ SA h) : At h (ce μ (zt p) (zc p)) p (ExB.ev a) F := by
  obtain ⟨e1, e2, e3, -, e5⟩ := i.2 p hy h1
  refine ⟨m, e1, e2, e3, e5, ?_⟩
  rw [← H.sub m.2.1 m.2.2.1, dY_id hs, H.mul (sub_mem (mem_K0 h _) (mem_K0 h _)) m.2.2.2, H.sub (mem_K0 h _) (mem_K0 h _), ce_ze, ce_et]

end At

end

end RV

end ExA

end KerrPerfectFluid
