import KerrSource.Core.Fold.TruncatedTools

/-! # Tools for the adapted path: evaluation without `κ`, jets, `ς∂_ς` -/

open Polynomial Set
open scoped ENNReal NNReal

namespace KerrPerfectFluid

variable [Spin]

namespace ExA

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

noncomputable section

namespace FoldT

/-! ## The Taylor formula for formal series -/

section evN

variable {B : Type} [NormedCommRing B] [NormedAlgebra ℝ B] [CompleteSpace B]

theorem evN_tay (z n α β : B) (h1 : α ^ 3 = 0) (h2 : α ^ 2 * β = 0) (h3 : α * β ^ 2 = 0) (h4 : β ^ 3 = 0) (N : ℕ) (m : B) (hm : m ^ N = 0)
    (F : Mu Fld) : evN (evF (z * (1 + α)) (n * (1 + β))) N m hm F = evN (evF z n) N m hm F + α * evN (evF z n) N m hm (mc V F)
      + β * evN (evF z n) N m hm (mc Vb F)
      + (1 / 2 : ℝ) • (α ^ 2 * (evN (evF z n) N m hm (mc V (mc V F)) - evN (evF z n) N m hm (mc V F)))
      + α * β * evN (evF z n) N m hm (mc V (mc Vb F))
      + (1 / 2 : ℝ) • (β ^ 2 * (evN (evF z n) N m hm (mc Vb (mc Vb F)) - evN (evF z n) N m hm (mc Vb F))) := by
  simp only [evN_apply, Finset.mul_sum, Finset.smul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [tay z n α β h1 h2 h3 h4]
  simp only [coeff_mc, map_sub, Algebra.smul_def]
  ring

end evN

/-! ## `κ₁`, `κ₂` -/

section kap

variable {N : ℕ} {E : Type} [NormedCommRing E] [NormedAlgebra ℝ E]

def Ka : Tr N E := Tr.sgl (1, 0, 0) 1
def Kb : Tr N E := Tr.sgl (0, 1, 0) 1
theorem sgl_dead {i : Ix} (h : ¬ live N i) (c : E) : (Tr.sgl i c : Tr N E) = 0 := Tr.ext' fun q hq => by
  show (if q = i ∧ live N q then c else 0) = 0
  rw [if_neg]; rintro ⟨rfl, h'⟩; exact h h'
theorem K_mul : (Ka * Ka : Tr N E) = Tr.sgl (2, 0, 0) 1 ∧ (Ka * Kb : Tr N E) = Tr.sgl (1, 1, 0) 1 ∧ (Kb * Kb : Tr N E) = Tr.sgl (0, 2, 0) 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> (try unfold Ka) <;> (try unfold Kb) <;> rw [Tr.sgl_mul, mul_one] <;> rfl
theorem K_cub : (Ka ^ 3 : Tr N E) = 0 ∧ (Ka ^ 2 * Kb : Tr N E) = 0 ∧ (Ka * Kb ^ 2 : Tr N E) = 0 ∧ (Kb ^ 3 : Tr N E) = 0 := by
  have h : ∀ i j : Ix, 3 ≤ i.1 + j.1 + (i.2.1 + j.2.1) → (Tr.sgl i 1 * Tr.sgl j 1 : Tr N E) = 0 := fun i j h => by
    rw [Tr.sgl_mul]; exact sgl_dead (fun h' => by have := h'.1; simp only [Prod.fst_add, Prod.snd_add] at this; omega) _
  obtain ⟨h1, h2, h3⟩ := K_mul (N := N) (E := E)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [pow_succ, pow_two, h1]; exact h _ _ (by norm_num)
  · rw [pow_two, h1]; exact h _ _ (by norm_num)
  · rw [pow_two, h3]; exact h _ _ (by norm_num)
  · rw [pow_succ, pow_two, h3]; exact h _ _ (by norm_num)
theorem k1_eq (ϖ : ℝ) : (Tr.k1 N ϖ : Tr N E) = ϖ • Ka := Tr.ext' fun q _ => by
  show (if _ then _ else _) = ϖ • (if _ then _ else _)
  rw [Algebra.algebraMap_eq_smul_one]; split_ifs <;> simp
theorem k2_eq (ϖ : ℝ) : (Tr.k2 N ϖ : Tr N E) = ϖ • Kb := Tr.ext' fun q _ => by
  show (if _ then _ else _) = ϖ • (if _ then _ else _)
  rw [Algebra.algebraMap_eq_smul_one]; split_ifs <;> simp

/-- The coefficients of a polynomial in `κ`. -/
theorem kc_poly {g0 g1 g2 g3 g4 g5 : Tr N E} (h0 : pz g0 = g0) (h1 : pz g1 = g1) (h2 : pz g2 = g2) (h3 : pz g3 = g3) (h4 : pz g4 = g4)
    (h5 : pz g5 = g5) {f : Tr N E} (hf : f = g0 + g1 * Ka + g2 * Kb + g3 * (Ka * Ka) + g4 * (Ka * Kb) + g5 * (Kb * Kb)) :
    kc 0 0 f = g0 ∧ kc 1 0 f = g1 ∧ kc 0 1 f = g2 ∧ kc 2 0 f = g3 ∧ kc 1 1 f = g4 := by
  obtain ⟨e1, e2, e3⟩ := K_mul (N := N) (E := E)
  have hf' : f = g0 * Tr.sgl (0, 0, 0) 1 + g1 * Tr.sgl (1, 0, 0) 1 + g2 * Tr.sgl (0, 1, 0) 1 + g3 * Tr.sgl (2, 0, 0) 1
      + g4 * Tr.sgl (1, 1, 0) 1 + g5 * Tr.sgl (0, 2, 0) 1 := by
    rw [hf, e1, e2, e3, show (Tr.sgl (0, 0, 0) 1 : Tr N E) = 1 from rfl, mul_one]; rfl
  have key : ∀ i j, i + j < 3 → kc i j f = g0 * (if i = 0 ∧ j = 0 then 1 else 0) + g1 * (if i = 1 ∧ j = 0 then 1 else 0)
      + g2 * (if i = 0 ∧ j = 1 then 1 else 0) + g3 * (if i = 2 ∧ j = 0 then 1 else 0) + g4 * (if i = 1 ∧ j = 1 then 1 else 0)
      + g5 * (if i = 0 ∧ j = 2 then 1 else 0) := fun i j hij => by
    rw [hf', kc_add, kc_add, kc_add, kc_add, kc_add, kc_mul hij h0, kc_mul hij h1, kc_mul hij h2, kc_mul hij h3, kc_mul hij h4, kc_mul hij h5,
      kc_sgl _ _ 0 0 (by norm_num), kc_sgl _ _ 1 0 (by norm_num), kc_sgl _ _ 0 1 (by norm_num), kc_sgl _ _ 2 0 (by norm_num),
      kc_sgl _ _ 1 1 (by norm_num), kc_sgl _ _ 0 2 (by norm_num)]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [key _ _ (by norm_num)] <;> simp

end kap

/-! ## The path without `κ` -/

section path

variable {fx : Fx} (p : Par fx) (u : Pth p.toRd) (a : ℕ) (ha : a ≤ 5)

theorem toPT_co (f : p.LP) (j : ℤ) : (p.toPT a ha f).co j = f.co j := (LA.map_laws (AlgHom.id ℝ ℝ) 1 (p.toPT_le a ha)).choose_spec.1 f j
theorem toPT_norm (f : p.LP) : ‖p.toPT a ha f‖ ≤ ‖f‖ := by
  have := (LA.map_laws (AlgHom.id ℝ ℝ) 1 (p.toPT_le a ha)).choose_spec.2 f
  rw [one_mul] at this; exact this

def Lk : p.PT a := Tr.ser p.N fun k => p.ν ^ k • p.toPT a ha (u.l k)
def Gk : p.PT a := Tr.ser p.N fun k => p.ν ^ k • p.toPT a ha (u.g k)
def Ik : p.PT a := Tr.ser p.N fun k => p.ν ^ k • p.toPT a ha (u.gi k)
/-- `ς`, `ς⁻¹`. -/
def sg : p.PT a := Tr.cst p.N (LA.sgl 1 1)
def si : p.PT a := Tr.cst p.N (LA.sgl (-1) 1)
def rk (x : ℝ) : p.PT a := algebraMap ℝ _ x + (x * (1 - x)) • Lk p u a ha
def Zk : p.PT a := si p a * (1 + Ik p u a ha)
def Nk (x : ℝ) : p.PT a := rk p u a ha x * sg p a * (1 + Gk p u a ha)
/-- The value at `x`, `κ = 0`. -/
def EK (x : ℝ) : Mu Fld →ₐ[ℝ] p.PT a := evN (evF (Zk p u a ha) (Nk p u a ha x)) p.N (Tr.km p.N p.ν) (Tr.km_pow _ _)

theorem sg_si : sg p a * si p a = 1 := by
  rw [sg, si, cst_mul, LA.sgl_mul]; simp only [mul_one]; rfl
theorem GI : (1 + Gk p u a ha) * (1 + Ik p u a ha) = 1 := by
  have h : Gk p u a ha + Ik p u a ha + Gk p u a ha * Ik p u a ha = 0 := by
    rw [Gk, Ik, ser_mul, ser_add, ser_add, ← ser_zero]
    congr 1; funext k
    have h1 := congrArg (p.toPT a ha) (u.inv k)
    rw [map_add, map_add, map_zero, map_sum] at h1
    rw [← smul_add, show ∑ q ∈ Finset.HasAntidiagonal.antidiagonal k, p.ν ^ q.1 • p.toPT a ha (u.g q.1) * p.ν ^ q.2 • p.toPT a ha (u.gi q.2)
      = p.ν ^ k • ∑ q ∈ Finset.HasAntidiagonal.antidiagonal k, p.toPT a ha (u.g q.1 * u.gi q.2) from ?_, ← smul_add, h1, smul_zero]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [smul_mul_smul_comm, ← pow_add, Finset.HasAntidiagonal.mem_antidiagonal.1 hq, map_mul]
  linear_combination h
theorem ZN (x : ℝ) : Zk p u a ha * Nk p u a ha x = rk p u a ha x := by
  unfold Zk Nk
  linear_combination (rk p u a ha x * (1 + Gk p u a ha) * (1 + Ik p u a ha)) * sg_si p a + rk p u a ha x * GI p u a ha

theorem pz_ser {N : ℕ} {E : Type} [NormedCommRing E] [NormedAlgebra ℝ E] (c : ℕ → E) : pz (Tr.ser N c) = Tr.ser N c := Tr.ext' fun q _ => by
  rw [pz_co]; show (if K00 N q then (if _ then _ else _) else _) = if _ then _ else _
  unfold K00; split_ifs <;> rfl
theorem pz_cst {N : ℕ} {E : Type} [NormedCommRing E] [NormedAlgebra ℝ E] (c : E) : pz (Tr.cst N c) = Tr.cst N c := Tr.ext' fun q hq => by
  rw [pz_co]; show (if K00 N q then (if q = (0, 0, 0) ∧ live N q then c else 0) else 0) = if q = (0, 0, 0) ∧ live N q then c else 0
  by_cases h : q = (0, 0, 0)
  · subst h; rw [if_pos ⟨rfl, rfl, hq.2⟩]
  · rw [if_neg (show ¬ (q = (0, 0, 0) ∧ live N q) from fun h' => h h'.1), ite_self]
theorem pz_km {N : ℕ} {E : Type} [NormedCommRing E] [NormedAlgebra ℝ E] (ν : ℝ) : pz (Tr.km N ν : Tr N E) = Tr.km N ν := Tr.ext' fun q hq => by
  rw [pz_co]; show (if K00 N q then (if q = (0, 0, 1) ∧ live N q then algebraMap ℝ E ν else 0) else 0) = if q = (0, 0, 1) ∧ live N q then algebraMap ℝ E ν else 0
  by_cases h : q = (0, 0, 1)
  · subst h; rw [if_pos ⟨rfl, rfl, hq.2⟩]
  · rw [if_neg (show ¬ (q = (0, 0, 1) ∧ live N q) from fun h' => h h'.1), ite_self]
theorem pz_pts (x : ℝ) : pz (Lk p u a ha) = Lk p u a ha ∧ pz (Gk p u a ha) = Gk p u a ha ∧ pz (rk p u a ha x) = rk p u a ha x ∧
    pz (Zk p u a ha) = Zk p u a ha ∧ pz (Nk p u a ha x) = Nk p u a ha x := by
  have h1 : pz (Lk p u a ha) = Lk p u a ha := pz_ser _
  have h2 : pz (Gk p u a ha) = Gk p u a ha := pz_ser _
  have h3 : pz (Ik p u a ha) = Ik p u a ha := pz_ser _
  have h4 : pz (rk p u a ha x) = rk p u a ha x := by rw [rk, map_add, map_smul, h1, AlgHom.commutes]
  refine ⟨h1, h2, h4, ?_, ?_⟩
  · rw [Zk, map_mul, map_add, map_one, h3, si, pz_cst]
  · rw [Nk, map_mul, map_mul, map_add, map_one, h2, h4, sg, pz_cst]
theorem pz_EK (x : ℝ) (F : Mu Fld) : pz (EK p u a ha x F) = EK p u a ha x F := by
  have h := evN_map (pz (N := p.N) (E := LA (Wpt p.Ro p.ri p.ri_pos p.ri_le a))) 1 pz_norm (Zk p u a ha) (Nk p u a ha x) le_rfl
    (Tr.km p.N p.ν) (Tr.km_pow _ _) (Tr.km p.N p.ν) (Tr.km_pow _ _) (pz_km _) F
  rw [(pz_pts p u a ha x).2.2.2.1, (pz_pts p u a ha x).2.2.2.2] at h
  exact h

/-- **The value along the path as a polynomial in `κ`.** `ri` is the inverse of `r`. -/
theorem at_poly (x : ℝ) (ri : p.PT a) (hr : rk p u a ha x * ri = 1) (hi : pz ri = ri) (F : Mu Fld) :
    let c := (x * (1 - x)) • ri
    let E := EK p u a ha x
    kc 0 0 (p.at_ u a ha x F) = E F ∧ kc 1 0 (p.at_ u a ha x F) = p.ϖ • (c * E (mc Vb F)) ∧
    kc 0 1 (p.at_ u a ha x F) = p.ϖ • (E (mc Vb F) - E (mc V F)) ∧
    kc 2 0 (p.at_ u a ha x F) = (p.ϖ ^ 2 / 2) • (c ^ 2 * (E (mc Vb (mc Vb F)) - E (mc Vb F))) ∧
    kc 1 1 (p.at_ u a ha x F) = p.ϖ ^ 2 • (c * (E (mc Vb (mc Vb F)) - E (mc V (mc Vb F)))) := by
  intro c E
  obtain ⟨k1, k2, k3, k4⟩ := K_cub (N := p.N) (E := LA (Wpt p.Ro p.ri p.ri_pos p.ri_le a))
  set A : p.PT a := Ka
  set B : p.PT a := Kb
  set o : p.PT a := algebraMap ℝ _ p.ϖ with ho
  set α : p.PT a := -(o * B) + o ^ 2 * B ^ 2 with hα
  set β : p.PT a := o * B + o * c * A + o ^ 2 * c * (A * B) with hβ
  have sm : ∀ (r : ℝ) (y : p.PT a), r • y = algebraMap ℝ (p.PT a) r * y := fun r y => Algebra.smul_def r y
  have hc : pz c = c := by rw [show c = (x * (1 - x)) • ri from rfl, map_smul, hi]
  have hE : ∀ F, pz (E F) = E F := pz_EK p u a ha x
  have ez : Tr.zP p.N p.ϖ (LA.sgl (-1) 1) (fun k => p.ν ^ k • p.toPT a ha (u.gi k)) = Zk p u a ha * (1 + α) := by
    unfold Tr.zP Zk si Ik
    rw [k2_eq, Algebra.smul_def, ← ho]; ring
  have en : Tr.nP p.N p.ϖ (algebraMap ℝ _ x) (LA.sgl 1 1) (fun k => p.ν ^ k • p.toPT a ha (u.l k)) (fun k => p.ν ^ k • p.toPT a ha (u.g k))
      = Nk p u a ha x * (1 + β) := by
    have e1 : Tr.rP p.N p.ϖ (algebraMap ℝ _ x) (fun k => p.ν ^ k • p.toPT a ha (u.l k)) = rk p u a ha x * (1 + o * c * A) := by
      unfold Tr.rP
      rw [k1_eq, show algebraMap ℝ (LA (Wpt p.Ro p.ri p.ri_pos p.ri_le a)) x * (1 - algebraMap ℝ _ x) = algebraMap ℝ _ (x * (1 - x)) by
        rw [map_mul, map_sub, map_one], cst_alg, cst_alg]
      show _ + _ * (Lk p u a ha + p.ϖ • A) = _
      rw [show rk p u a ha x * (1 + o * c * A) = rk p u a ha x + o * A * algebraMap ℝ _ (x * (1 - x)) * (rk p u a ha x * ri) by
        rw [show c = (x * (1 - x)) • ri from rfl, sm]; ring, hr, rk, sm, sm]
      ring
    unfold Tr.nP
    rw [e1, k2_eq, Algebra.smul_def, ← ho, Nk, sg, Gk]
    ring
  have q1 : α ^ 3 = 0 := by rw [hα]; linear_combination (o ^ 3 * (-1 + o * B) ^ 3) * k4
  have q2 : α ^ 2 * β = 0 := by
    rw [hα, hβ]; linear_combination (o ^ 3 * (-1 + o * B) ^ 2) * k4 + (o ^ 3 * (-1 + o * B) ^ 2 * c * (1 + o * B)) * k3
  have q3 : α * β ^ 2 = 0 := by
    rw [hα, hβ]
    linear_combination (o ^ 3 * (-1 + o * B)) * k4 + (o ^ 3 * (-1 + o * B) * c * (1 + o * B) * 2) * k3
      + (o ^ 3 * (-1 + o * B) * c ^ 2 * (1 + o * B) ^ 2) * k2
  have q4 : β ^ 3 = 0 := by
    rw [hβ]
    linear_combination (o ^ 3) * k4 + (3 * o ^ 3 * c * (1 + o * B)) * k3 + (3 * o ^ 3 * c ^ 2 * (1 + o * B) ^ 2) * k2
      + (o ^ 3 * c ^ 3 * (1 + o * B) ^ 3) * k1
  have ev : p.at_ u a ha x F = E F + α * E (mc V F) + β * E (mc Vb F) + (1 / 2 : ℝ) • (α ^ 2 * (E (mc V (mc V F)) - E (mc V F)))
      + α * β * E (mc V (mc Vb F)) + (1 / 2 : ℝ) • (β ^ 2 * (E (mc Vb (mc Vb F)) - E (mc Vb F))) := by
    have h := evN_tay (Zk p u a ha) (Nk p u a ha x) α β q1 q2 q3 q4 p.N (Tr.km p.N p.ν) (Tr.km_pow _ _) F
    rw [← ez, ← en] at h
    exact h
  have hpo : pz o = o := AlgHom.commutes _ _
  set f1 := E (mc V F)
  set f2 := E (mc Vb F)
  set f11 := E (mc V (mc V F))
  set f12 := E (mc V (mc Vb F))
  set f22 := E (mc Vb (mc Vb F))
  have half : ∀ y : p.PT a, (1 / 2 : ℝ) • y = algebraMap ℝ _ (1 / 2 : ℝ) * y := fun y => sm _ _
  set t2 : p.PT a := algebraMap ℝ _ (1 / 2 : ℝ) with ht2
  have ht : t2 * 2 = 1 := by
    rw [ht2, ← map_ofNat (algebraMap ℝ (p.PT a)) 2, ← map_mul]; norm_num
  have hpt : pz t2 = t2 := AlgHom.commutes _ _
  have P := kc_poly (g0 := E F) (g1 := o * (c * f2)) (g2 := o * (f2 - f1)) (g3 := t2 * o ^ 2 * (c ^ 2 * (f22 - f2)))
    (g4 := o ^ 2 * (c * (f22 - f12))) (g5 := o ^ 2 * f1 + t2 * o ^ 2 * (f11 - f1) - o ^ 2 * f12 + t2 * o ^ 2 * (f22 - f2))
    (hE F) (by simp only [map_mul, hpo, hc]; rw [hE]) (by simp only [map_mul, map_sub, hpo]; rw [hE, hE])
    (by simp only [map_mul, map_sub, map_pow, hpo, hpt, hc]; rw [hE, hE]) (by simp only [map_mul, map_sub, map_pow, hpo, hc]; rw [hE, hE])
    (by simp only [map_mul, map_add, map_sub, map_pow, hpo, hpt]; rw [hE, hE, hE, hE, hE]) (f := p.at_ u a ha x F) (by
      rw [ev, half, half]
      have w1 : α ^ 2 = o ^ 2 * B ^ 2 := by rw [hα]; linear_combination (-2 * o ^ 3 + o ^ 4 * B) * k4
      have w2 : α * β = -(o ^ 2 * B ^ 2) - o ^ 2 * c * (A * B) := by
        rw [hα, hβ]; linear_combination (o ^ 3) * k4 + (o ^ 4 * c * B) * k3
      have w3 : β ^ 2 = o ^ 2 * B ^ 2 + 2 * o ^ 2 * c * (A * B) + o ^ 2 * c ^ 2 * A ^ 2 := by
        rw [hβ]; linear_combination (2 * o ^ 3 * c + 2 * o ^ 3 * c * 0) * k3 + (2 * o ^ 3 * c ^ 2 + o ^ 4 * c ^ 2 * B) * k2
      rw [w1, w2, w3, hα, hβ]
      linear_combination (o ^ 2 * c * (A * B) * (f22 - f2)) * ht)
  have so : ∀ y : p.PT a, p.ϖ • y = o * y := fun y => sm _ _
  have so2 : ∀ y : p.PT a, p.ϖ ^ 2 • y = o ^ 2 * y := fun y => by rw [sm, map_pow]
  have so3 : ∀ y : p.PT a, (p.ϖ ^ 2 / 2) • y = t2 * o ^ 2 * y := fun y => by
    rw [show p.ϖ ^ 2 / 2 = 1 / 2 * p.ϖ ^ 2 by ring, mul_smul, so2, half, mul_assoc]
  rw [so, so, so2, so3]
  exact P

end path

end FoldT

end

end ExA

end KerrPerfectFluid
