import KerrSource.Analysis.CutOff

/-! # The conformal map `P1 + i ϖ Q1 = Σ A_k ζ^k + Σ A'_k ζ^{-k}` near the unit sphere -/

open scoped ContDiff Topology

namespace KerrPerfectFluid

variable [Spin]

noncomputable section

namespace ExB

private theorem Conf_pas {c : ℝ} (hc : 0 ≤ c) {A : ℕ → ℝ} (hA : WS1 (2 * c) A) :
    Summable (fun q : ℕ × ℕ => ((q.1 + q.2).choose q.1 : ℝ) * (|A (q.1 + q.2)| * c ^ (q.1 + q.2))) ∧
    ∑' q : ℕ × ℕ, ((q.1 + q.2).choose q.1 : ℝ) * (|A (q.1 + q.2)| * c ^ (q.1 + q.2)) = wn1 (2 * c) A := by
  set g : ℕ × ℕ → ℝ := fun q => ((q.1 + q.2).choose q.1 : ℝ) * (|A (q.1 + q.2)| * c ^ (q.1 + q.2)) with hg
  have h0 : ∀ q, 0 ≤ g q := fun q => by positivity
  have hs : ∀ n, ∑ q ∈ Finset.HasAntidiagonal.antidiagonal n, g q = |A n| * (2 * c) ^ n := by
    intro n
    have h1 : ∀ q ∈ Finset.HasAntidiagonal.antidiagonal n, g q = (n.choose q.1 : ℝ) * (|A n| * c ^ n) := by
      intro q hq
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
      simp only [hg, hq]
    have h2 : ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) = 2 ^ n := by exact_mod_cast Nat.sum_range_choose n
    rw [Finset.sum_congr rfl h1, ← Finset.sum_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk (fun q : ℕ × ℕ => (n.choose q.1 : ℝ))]
    simp only [h2]
    rw [mul_pow]; ring
  let e := Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)
  have ht : ∀ n, ∑' y : (Finset.HasAntidiagonal.antidiagonal n : Finset (ℕ × ℕ)), (g ∘ e) ⟨n, y⟩ = |A n| * (2 * c) ^ n := by
    intro n
    rw [← hs n]
    exact Finset.tsum_subtype _ g
  have hS : Summable (g ∘ e) := by
    refine (summable_sigma_of_nonneg (f := g ∘ e) (fun x => h0 _)).2 ⟨fun n => (hasSum_fintype _).summable, ?_⟩
    simp only [ht]; exact hA
  refine ⟨e.summable_iff.1 hS, ?_⟩
  rw [← e.tsum_eq g]
  have h3 := hS.tsum_sigma
  simp only [ht] at h3
  exact h3

private theorem Conf_le {c : ℝ} (hc : 0 ≤ c) {A : ℕ → ℝ} (hA : WS1 (2 * c) A) {a : Arr} (φ : ℕ × ℕ → ℕ × ℕ)
    (hφ : Function.Injective φ) (h : ∀ q, |a q| * c ^ (q.1 + q.2) ≤
      (((φ q).1 + (φ q).2).choose (φ q).1 : ℝ) * (|A ((φ q).1 + (φ q).2)| * c ^ ((φ q).1 + (φ q).2))) :
    WS c a ∧ wn c a ≤ wn1 (2 * c) A := by
  obtain ⟨h1, h2⟩ := Conf_pas hc hA
  have h3 := h1.comp_injective hφ
  have h4 : WS c a := Summable.of_nonneg_of_le (fun q => by positivity) h h3
  refine ⟨h4, ?_⟩
  rw [← h2]
  exact (h4.tsum_le_tsum h h3).trans (tsum_comp_le_tsum_of_inj h1 (fun q => by positivity) hφ)

theorem reA_le {c : ℝ} (hc : 1 ≤ c) {A : ℕ → ℝ} (hA : WS1 (2 * c) A) :
    WS c (reA A) ∧ wn c (reA A) ≤ wn1 (2 * c) A := by
  refine Conf_le (by linarith) hA (fun q => (2 * q.1, q.2)) (fun p q h => ?_) fun q => ?_
  · simp only [Prod.mk.injEq] at h
    exact Prod.ext (by omega) h.2
  · have h1 : c ^ (q.1 + q.2) ≤ c ^ (2 * q.1 + q.2) := pow_le_pow_right₀ hc (by omega)
    simp only [reA, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Nat.abs_cast]
    rw [mul_assoc]
    gcongr

theorem imA_le {c : ℝ} (hc : 1 ≤ c) {A : ℕ → ℝ} (hA : WS1 (2 * c) A) :
    WS c (imA A) ∧ wn c (imA A) ≤ wn1 (2 * c) A := by
  refine Conf_le (by linarith) hA (fun q => (2 * q.1 + 1, q.2)) (fun p q h => ?_) fun q => ?_
  · simp only [Prod.mk.injEq] at h
    exact Prod.ext (by omega) h.2
  · have h1 : c ^ (q.1 + q.2) ≤ c ^ (2 * q.1 + 1 + q.2) := pow_le_pow_right₀ hc (by omega)
    simp only [imA, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Nat.abs_cast]
    rw [mul_assoc]
    gcongr

/-- Cauchy-Riemann on coefficients. -/
theorem cr1_arr (A : ℕ → ℝ) : (fun q => 2 * Dy (reA A) q) = fun q => -Dz (imA A) q := by
  funext ⟨i, j⟩
  have e1 : 2 * i + 1 + (j + 1) = 2 * (i + 1) + j := by omega
  have h := Nat.choose_succ_right_eq (2 * (i + 1) + j) (2 * i + 1)
  have e2 : 2 * (i + 1) + j - (2 * i + 1) = j + 1 := by omega
  rw [e2] at h
  have h' : ((2 * (i + 1) + j).choose (2 * (i + 1)) : ℝ) * (2 * i + 1 + 1) = (2 * (i + 1) + j).choose (2 * i + 1) * (j + 1) := by
    exact_mod_cast h
  simp only [Dy, Dz, reA, imA, e1, pow_succ]
  linear_combination (-(-1) ^ i * A (2 * (i + 1) + j)) * h'

theorem cr2_arr (A : ℕ → ℝ) (i j : ℕ) : (2 * i + 1) * imA A (i, j) = Dz (reA A) (i, j) := by
  have e1 : 2 * i + 1 + j = 2 * i + (j + 1) := by omega
  have h := Nat.choose_succ_right_eq (2 * i + (j + 1)) (2 * i)
  have e2 : 2 * i + (j + 1) - 2 * i = j + 1 := by omega
  rw [e2] at h
  have h' : ((2 * i + (j + 1)).choose (2 * i + 1) : ℝ) * (2 * i + 1) = (2 * i + (j + 1)).choose (2 * i) * (j + 1) := by
    exact_mod_cast h
  simp only [Dz, reA, imA, e1]
  linear_combination ((-1) ^ i * A (2 * i + (j + 1))) * h'

/-- `Σ (2i+1) a_ij y^i z^j = ev a + 2 y ev (Dy a)`. -/
private theorem Conf_odd {c : ℝ} {a : Arr} (ha : WS c a) {p : Pt} (hp : p ∈ box c) :
    ∑' q : ℕ × ℕ, (2 * q.1 + 1) * a q * (p.1 ^ q.1 * p.2 ^ q.2) = ev a p + 2 * p.1 * ev (Dy a) p := by
  obtain ⟨c', h1, h2⟩ := exists_between (max_lt hp.1 hp.2)
  have h3 := (le_max_left _ _).trans_lt h1
  have h4 := (le_max_right _ _).trans_lt h1
  have h5 := ev_summable (Dy_le ((abs_nonneg _).trans_lt h3) h2 ha).1 h3.le h4.le
  have h6 := ev_summable ha hp.1.le hp.2.le
  let s : ℕ × ℕ → ℕ × ℕ := fun q => (q.1 + 1, q.2)
  have hs : Function.Injective s := fun x y h => by
    simp only [s, Prod.mk.injEq] at h
    exact Prod.ext (by omega) h.2
  let f : ℕ × ℕ → ℝ := fun q => 2 * q.1 * a q * (p.1 ^ q.1 * p.2 ^ q.2)
  have hf : ∀ q, f (s q) = 2 * p.1 * (Dy a q * (p.1 ^ q.1 * p.2 ^ q.2)) := fun q => by
    simp only [f, s, Dy, pow_succ]; push_cast; ring
  have hz : ∀ q ∉ Set.range s, f q = 0 := fun q hq => by
    rcases q with ⟨_ | i, j⟩
    · simp [f]
    · exact absurd ⟨(i, j), rfl⟩ hq
  have h7 : HasSum f (2 * p.1 * ev (Dy a) p) := by
    rw [← hs.hasSum_iff hz, show f ∘ s = fun q => 2 * p.1 * (Dy a q * (p.1 ^ q.1 * p.2 ^ q.2)) from funext hf]
    exact h5.hasSum.mul_left (2 * p.1)
  have h8 := h6.hasSum.add h7
  rw [show ev a p = ∑' q : ℕ × ℕ, a q * (p.1 ^ q.1 * p.2 ^ q.2) from rfl, ← h8.tsum_eq]
  exact tsum_congr fun q => by simp only [f]; ring

private theorem Conf_cr {c : ℝ} (hc : 1 ≤ c) {A : ℕ → ℝ} (hA : WS1 (2 * c) A) {p : Pt} (hp : p ∈ box c) :
    2 * ev (Dy (reA A)) p = -ev (Dz (imA A)) p ∧
      ev (imA A) p + 2 * p.1 * ev (Dy (imA A)) p = ev (Dz (reA A)) p := by
  constructor
  · simp only [ev]
    rw [← tsum_mul_left, ← tsum_neg]
    refine tsum_congr fun q => ?_
    linear_combination (p.1 ^ q.1 * p.2 ^ q.2) * congrFun (cr1_arr A) q
  · rw [← Conf_odd (imA_le hc hA).1 hp]
    exact tsum_congr fun q => by rw [cr2_arr A q.1 q.2]

/-- The set where both series converge. -/
def UU (c : ℝ) : Set Pt := {p | p ∈ box c ∧ 0 < p.1 + p.2 ^ 2 ∧ inv p ∈ box c}
def collar (δ : ℝ) : Set Pt := {p | 0 ≤ p.1 ∧ |p.1 + p.2 ^ 2 - 1| ≤ δ}

private theorem Conf_inv_cd : ContDiffOn ℝ ∞ inv {p : Pt | 0 < p.1 + p.2 ^ 2} := by
  have h : ∀ p ∈ {p : Pt | 0 < p.1 + p.2 ^ 2}, p.1 + p.2 ^ 2 ≠ 0 := fun p hp => ne_of_gt hp
  have h1 : ContDiffOn ℝ ∞ (fun p : Pt => p.1 + p.2 ^ 2) {p : Pt | 0 < p.1 + p.2 ^ 2} := by fun_prop
  exact (contDiffOn_fst.div (h1.pow 2) fun p hp => pow_ne_zero 2 (h p hp)).prodMk (contDiffOn_snd.div h1 h)

theorem isOpen_UU (c : ℝ) : IsOpen (UU c) := by
  have h1 : IsOpen {p : Pt | 0 < p.1 + p.2 ^ 2} := isOpen_lt continuous_const (by fun_prop)
  exact (isOpen_box c).inter (Conf_inv_cd.continuousOn.isOpen_inter_preimage h1 (isOpen_box c))

theorem isClosed_collar (δ : ℝ) : IsClosed (collar δ) := by
  have h1 : IsClosed {p : Pt | 0 ≤ p.1} := isClosed_le continuous_const continuous_fst
  have h2 : IsClosed {p : Pt | |p.1 + p.2 ^ 2 - 1| ≤ δ} := isClosed_le (by fun_prop) continuous_const
  exact h1.inter h2

theorem collar_sub {c : ℝ} (hc : 1 < c) : ∃ δ, 0 < δ ∧ δ ≤ 1 / 2 ∧ collar δ ⊆ UU ((1 + c) / 2) := by
  set b := (1 + c) / 2 with hb
  have hb1 : 1 < b := by rw [hb]; linarith
  refine ⟨min (1 / 2) ((b - 1) / (2 * b)), lt_min (by norm_num) (div_pos (by linarith) (by linarith)), min_le_left _ _, ?_⟩
  rintro ⟨y, z⟩ ⟨hy, hr⟩
  simp only at hy hr
  have h1 := hr.trans (min_le_left _ _)
  have h2 := hr.trans (min_le_right _ _)
  rw [le_div_iff₀ (by linarith)] at h2
  set ρ := y + z ^ 2 with hρ
  have h3 := abs_le.1 h1
  have h4 : ρ - 1 ≤ |ρ - 1| := le_abs_self _
  have h5 : 1 - ρ ≤ |ρ - 1| := by rw [abs_sub_comm]; exact le_abs_self _
  have h6 : 0 < ρ := by linarith
  have h7 : ρ < b := by nlinarith [abs_nonneg (ρ - 1)]
  have h8 : 1 < b * ρ := by nlinarith [abs_nonneg (ρ - 1)]
  have h9 : z ^ 2 ≤ ρ := by linarith
  have hz : ∀ w : ℝ, w ^ 2 < b → |w| < b := fun w hw => abs_lt_of_sq_lt_sq (by nlinarith) (by linarith)
  refine ⟨⟨?_, hz z (by linarith)⟩, h6, ?_, hz _ ?_⟩
  · show |y| < b
    rw [abs_of_nonneg hy]; nlinarith [sq_nonneg z]
  · show |y / ρ ^ 2| < b
    rw [abs_of_nonneg (by positivity), div_lt_iff₀ (by positivity)]
    nlinarith [sq_nonneg z]
  · show (z / ρ) ^ 2 < b
    rw [div_pow, div_lt_iff₀ (by positivity)]
    nlinarith

theorem UU_mono {c c' : ℝ} (h : c' ≤ c) : UU c' ⊆ UU c := fun _ hp =>
  ⟨⟨hp.1.1.trans_le h, hp.1.2.trans_le h⟩, hp.2.1, ⟨hp.2.2.1.trans_le h, hp.2.2.2.trans_le h⟩⟩

theorem contDiffOn_inv (c : ℝ) : ContDiffOn ℝ ∞ inv (UU c) := Conf_inv_cd.mono fun _ hp => hp.2.1

theorem cPQ_smooth {c : ℝ} (hc : 1 ≤ c) {A A' : ℕ → ℝ} (hA : WS1 (2 * c) A) (hA' : WS1 (2 * c) A') :
    ContDiffOn ℝ ∞ (cP A A') (UU c) ∧ ContDiffOn ℝ ∞ (cQ A A') (UU c) := by
  have h1 : UU c ⊆ box c := fun _ hp => hp.1
  have h2 : Set.MapsTo inv (UU c) (box c) := fun _ hp => hp.2.2
  have h3 : ContDiffOn ℝ ∞ (fun p : Pt => p.1 + p.2 ^ 2) (UU c) := by fun_prop
  exact ⟨((contDiffOn_ev (reA_le hc hA).1).mono h1).add ((contDiffOn_ev (reA_le hc hA').1).comp (contDiffOn_inv c) h2),
    ((contDiffOn_ev (imA_le hc hA).1).mono h1).sub
      (((contDiffOn_ev (imA_le hc hA').1).comp (contDiffOn_inv c) h2).div h3 fun _ hp => ne_of_gt hp.2.1)⟩

/-- The derivatives of `inv` and of `1/ρ`. -/
private theorem Conf_dinv {p : Pt} (h : p.1 + p.2 ^ 2 ≠ 0) :
    HasFDerivAt (fun q : Pt => (q.1 + q.2 ^ 2)⁻¹) ((-1 / (p.1 + p.2 ^ 2) ^ 2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (-(2 * p.2) / (p.1 + p.2 ^ 2) ^ 2) • ContinuousLinearMap.snd ℝ ℝ ℝ) p ∧
    HasFDerivAt inv (((1 / (p.1 + p.2 ^ 2) ^ 2 - 2 * p.1 / (p.1 + p.2 ^ 2) ^ 3) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (-(4 * p.1 * p.2) / (p.1 + p.2 ^ 2) ^ 3) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      ((-p.2 / (p.1 + p.2 ^ 2) ^ 2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (1 / (p.1 + p.2 ^ 2) - 2 * p.2 ^ 2 / (p.1 + p.2 ^ 2) ^ 2) • ContinuousLinearMap.snd ℝ ℝ ℝ)) p := by
  have f1 : HasFDerivAt (fun q : Pt => q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) p := hasFDerivAt_fst
  have f2 : HasFDerivAt (fun q : Pt => q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) p := hasFDerivAt_snd
  have g1 : HasFDerivAt (fun q : Pt => (q.1 + q.2 ^ 2)⁻¹) ((-1 / (p.1 + p.2 ^ 2) ^ 2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (-(2 * p.2) / (p.1 + p.2 ^ 2) ^ 2) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    refine ((hasDerivAt_inv h).comp_hasFDerivAt p (f1.add (f2.pow 2))).congr_fderiv ?_
    ext <;> simp <;> field_simp
  refine ⟨g1, HasFDerivAt.prodMk ?_ ?_⟩
  · have e : (fun q : Pt => q.1 / (q.1 + q.2 ^ 2) ^ 2) = fun q : Pt => q.1 * (q.1 + q.2 ^ 2)⁻¹ ^ 2 := by
      funext q; rw [inv_pow, div_eq_mul_inv]
    rw [e]
    refine (f1.mul (g1.pow 2)).congr_fderiv ?_
    ext <;> simp <;> field_simp <;> ring
  · have e : (fun q : Pt => q.2 / (q.1 + q.2 ^ 2)) = fun q : Pt => q.2 * (q.1 + q.2 ^ 2)⁻¹ := by
      funext q; rw [div_eq_mul_inv]
    rw [e]
    refine (f2.mul g1).congr_fderiv ?_
    ext <;> simp <;> field_simp
    ring

/-- Chain rule for `ev a ∘ inv`. -/
private theorem Conf_comp {c : ℝ} {a : Arr} (ha : WS c a) {p : Pt} (hp : p ∈ UU c) :
    HasFDerivAt (fun q => ev a (inv q))
      ((ev (Dy a) (inv p) * (1 / (p.1 + p.2 ^ 2) ^ 2 - 2 * p.1 / (p.1 + p.2 ^ 2) ^ 3) +
        ev (Dz a) (inv p) * (-p.2 / (p.1 + p.2 ^ 2) ^ 2)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (ev (Dy a) (inv p) * (-(4 * p.1 * p.2) / (p.1 + p.2 ^ 2) ^ 3) +
        ev (Dz a) (inv p) * (1 / (p.1 + p.2 ^ 2) - 2 * p.2 ^ 2 / (p.1 + p.2 ^ 2) ^ 2)) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  refine ((hasFDerivAt_ev ha hp.2.2).comp p (Conf_dinv (ne_of_gt hp.2.1)).2).congr_fderiv ?_
  ext <;> simp

/-- The jets of `cP`, `cQ`. -/
private theorem Conf_jets {c : ℝ} (hc : 1 ≤ c) {A A' : ℕ → ℝ} (hA : WS1 (2 * c) A) (hA' : WS1 (2 * c) A') {p : Pt}
    (hp : p ∈ UU c) :
    dy (cP A A') p = ev (Dy (reA A)) p + (ev (Dy (reA A')) (inv p) * (1 / (p.1 + p.2 ^ 2) ^ 2 - 2 * p.1 / (p.1 + p.2 ^ 2) ^ 3) +
        ev (Dz (reA A')) (inv p) * (-p.2 / (p.1 + p.2 ^ 2) ^ 2)) ∧
    dz (cP A A') p = ev (Dz (reA A)) p + (ev (Dy (reA A')) (inv p) * (-(4 * p.1 * p.2) / (p.1 + p.2 ^ 2) ^ 3) +
        ev (Dz (reA A')) (inv p) * (1 / (p.1 + p.2 ^ 2) - 2 * p.2 ^ 2 / (p.1 + p.2 ^ 2) ^ 2)) ∧
    dy (cQ A A') p = ev (Dy (imA A)) p - ((ev (Dy (imA A')) (inv p) * (1 / (p.1 + p.2 ^ 2) ^ 2 - 2 * p.1 / (p.1 + p.2 ^ 2) ^ 3) +
        ev (Dz (imA A')) (inv p) * (-p.2 / (p.1 + p.2 ^ 2) ^ 2)) * (p.1 + p.2 ^ 2)⁻¹ +
        ev (imA A') (inv p) * (-1 / (p.1 + p.2 ^ 2) ^ 2)) ∧
    dz (cQ A A') p = ev (Dz (imA A)) p - ((ev (Dy (imA A')) (inv p) * (-(4 * p.1 * p.2) / (p.1 + p.2 ^ 2) ^ 3) +
        ev (Dz (imA A')) (inv p) * (1 / (p.1 + p.2 ^ 2) - 2 * p.2 ^ 2 / (p.1 + p.2 ^ 2) ^ 2)) * (p.1 + p.2 ^ 2)⁻¹ +
        ev (imA A') (inv p) * (-(2 * p.2) / (p.1 + p.2 ^ 2) ^ 2)) := by
  have h1 := (hasFDerivAt_ev (reA_le hc hA).1 hp.1).add (Conf_comp (reA_le hc hA').1 hp)
  have h2 := (hasFDerivAt_ev (imA_le hc hA).1 hp.1).sub
    ((Conf_comp (imA_le hc hA').1 hp).mul (Conf_dinv (ne_of_gt hp.2.1)).1)
  have e1 : cP A A' = ev (reA A) + fun q => ev (reA A') (inv q) := rfl
  have e2 : cQ A A' = ev (imA A) - ((fun q => ev (imA A') (inv q)) * fun q : Pt => (q.1 + q.2 ^ 2)⁻¹) := by
    funext q; simp [cQ, div_eq_mul_inv]
  rw [e1, e2]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [dy, h1.fderiv]; simp
  · rw [dz, h1.fderiv]; simp
  · rw [dy, h2.fderiv]; simp; ring
  · rw [dz, h2.fderiv]; simp; ring

private theorem Conf_alg {y z ρ a b m n M : ℝ} (h : ρ ≠ 0) (hy : y = ρ - z ^ 2) (h1 : 2 * a = -n)
    (h2 : M + 2 * (y / ρ ^ 2) * m = b) :
    2 * (a * (1 / ρ ^ 2 - 2 * y / ρ ^ 3) + b * (-z / ρ ^ 2)) =
      (m * (-(4 * y * z) / ρ ^ 3) + n * (1 / ρ - 2 * z ^ 2 / ρ ^ 2)) * ρ⁻¹ + M * (-(2 * z) / ρ ^ 2) ∧
    -(M / ρ) - 2 * y * ((m * (1 / ρ ^ 2 - 2 * y / ρ ^ 3) + n * (-z / ρ ^ 2)) * ρ⁻¹ + M * (-1 / ρ ^ 2)) =
      a * (-(4 * y * z) / ρ ^ 3) + b * (1 / ρ - 2 * z ^ 2 / ρ ^ 2) := by
  obtain rfl : n = -(2 * a) := by linarith
  subst h2 hy
  constructor <;> field_simp <;> ring

/-- Cauchy-Riemann for `cP`, `cQ`. -/
theorem cPQ_cr {c : ℝ} (hc : 1 ≤ c) {A A' : ℕ → ℝ} (hA : WS1 (2 * c) A) (hA' : WS1 (2 * c) A') {p : Pt} (hp : p ∈ UU c) :
    2 * dy (cP A A') p = -dz (cQ A A') p ∧ cQ A A' p + 2 * p.1 * dy (cQ A A') p = dz (cP A A') p := by
  obtain ⟨j1, j2, j3, j4⟩ := Conf_jets hc hA hA' hp
  obtain ⟨r1, r2⟩ := Conf_cr hc hA hp.1
  obtain ⟨s1, s2⟩ := Conf_cr hc hA' hp.2.2
  obtain ⟨t1, t2⟩ := Conf_alg (ne_of_gt hp.2.1) (y := p.1) (z := p.2) (by ring) s1 s2
  rw [j1, j2, j3, j4, cQ]
  constructor
  · linear_combination r1 + t1
  · linear_combination r2 + t2

private theorem Conf_b1 {N H r u v s t : ℝ} (hN : 0 ≤ N) (hr : |r| ≤ N) (hu : |u| ≤ N) (hv : |v| ≤ N) (hs : |s| ≤ H)
    (ht : |t| ≤ H) : |r + (u * s + v * t)| ≤ N + 2 * (N * H) := by
  have h1 : |u * s| ≤ N * H := by rw [abs_mul]; exact mul_le_mul hu hs (abs_nonneg _) hN
  have h2 : |v * t| ≤ N * H := by rw [abs_mul]; exact mul_le_mul hv ht (abs_nonneg _) hN
  have h3 := abs_add_le r (u * s + v * t)
  have h4 := abs_add_le (u * s) (v * t)
  linarith

private theorem Conf_b2 {N H r u v s t g M w : ℝ} (hN : 0 ≤ N) (hr : |r| ≤ N) (hu : |u| ≤ N) (hv : |v| ≤ N)
    (hs : |s| ≤ H) (ht : |t| ≤ H) (hg : |g| ≤ H) (hM : |M| ≤ N) (hw : |w| ≤ H) :
    |r - ((u * s + v * t) * g + M * w)| ≤ N + 2 * (N * H) * H + N * H := by
  have h0 := Conf_b1 hN (r := 0) (by simpa using hN) hu hv hs ht
  have hH := (abs_nonneg _).trans hs
  have h1 : |u * s + v * t| ≤ 2 * (N * H) := by
    have h1 : |u * s| ≤ N * H := by rw [abs_mul]; exact mul_le_mul hu hs (abs_nonneg _) hN
    have h2 : |v * t| ≤ N * H := by rw [abs_mul]; exact mul_le_mul hv ht (abs_nonneg _) hN
    have h4 := abs_add_le (u * s) (v * t)
    linarith
  have h2 : |(u * s + v * t) * g| ≤ 2 * (N * H) * H := by
    rw [abs_mul]; exact mul_le_mul h1 hg (abs_nonneg _) (by positivity)
  have h3 : |M * w| ≤ N * H := by rw [abs_mul]; exact mul_le_mul hM hw (abs_nonneg _) hN
  have h4 := abs_sub r ((u * s + v * t) * g + M * w)
  have h5 := abs_add_le ((u * s + v * t) * g) (M * w)
  linarith

/-- Bounds of the derivatives of `inv` for `ρ ≥ 1/2`, `|y|, |z| ≤ b`. -/
private theorem Conf_b3 {y z ρ b : ℝ} (hb : 1 ≤ b) (hy : |y| ≤ b) (hz : |z| ≤ b) (hρ : 1 / 2 ≤ ρ) :
    |1 / ρ ^ 2 - 2 * y / ρ ^ 3| ≤ 32 * b ^ 2 ∧ |-(4 * y * z) / ρ ^ 3| ≤ 32 * b ^ 2 ∧ |-z / ρ ^ 2| ≤ 32 * b ^ 2 ∧
    |1 / ρ - 2 * z ^ 2 / ρ ^ 2| ≤ 32 * b ^ 2 ∧ |ρ⁻¹| ≤ 32 * b ^ 2 ∧ |-1 / ρ ^ 2| ≤ 32 * b ^ 2 ∧
    |-(2 * z) / ρ ^ 2| ≤ 32 * b ^ 2 := by
  have h0 : 0 < ρ := by linarith
  obtain ⟨x, hx⟩ : ∃ x, x = ρ⁻¹ := ⟨_, rfl⟩
  have x0 : 0 ≤ x := by rw [hx]; positivity
  have x1 : x ≤ 2 := by rw [hx, inv_le_comm₀ h0 (by norm_num)]; linarith
  have x2 : x ^ 2 ≤ 4 := by nlinarith
  have x3 : x ^ 3 ≤ 8 := by nlinarith [sq_nonneg x]
  have bb : b ≤ b ^ 2 := by nlinarith
  have b1 : 1 ≤ b ^ 2 := one_le_pow₀ hb
  have zz : |z| ^ 2 ≤ b ^ 2 := by gcongr
  have yz : |y| * |z| ≤ b ^ 2 := by rw [sq]; exact mul_le_mul hy hz (abs_nonneg _) (by linarith)
  have ax : |x| = x := abs_of_nonneg x0
  have e1 : 1 / ρ ^ 2 - 2 * y / ρ ^ 3 = x ^ 2 - 2 * y * x ^ 3 := by rw [hx]; field_simp
  have e2 : -(4 * y * z) / ρ ^ 3 = -(4 * y * z * x ^ 3) := by rw [hx]; field_simp
  have e3 : -z / ρ ^ 2 = -(z * x ^ 2) := by rw [hx]; field_simp
  have e4 : 1 / ρ - 2 * z ^ 2 / ρ ^ 2 = x - 2 * z ^ 2 * x ^ 2 := by rw [hx]; field_simp
  have e6 : -1 / ρ ^ 2 = -(x ^ 2) := by rw [hx]; field_simp
  have e7 : -(2 * z) / ρ ^ 2 = -(2 * z * x ^ 2) := by rw [hx]; field_simp
  rw [e1, e2, e3, e4, e6, e7, ← hx]
  have q1 : |y| * x ^ 3 ≤ b * 8 := mul_le_mul hy x3 (by positivity) (by linarith)
  have q2 : |y| * |z| * x ^ 3 ≤ b ^ 2 * 8 := mul_le_mul yz x3 (by positivity) (by positivity)
  have q3 : |z| * x ^ 2 ≤ b * 4 := mul_le_mul hz x2 (by positivity) (by linarith)
  have q4 : |z| ^ 2 * x ^ 2 ≤ b ^ 2 * 4 := mul_le_mul zz x2 (by positivity) (by positivity)
  refine ⟨(abs_sub _ _).trans ?_, ?_, ?_, (abs_sub _ _).trans ?_, ?_, ?_, ?_⟩ <;>
    simp only [abs_neg, abs_mul, abs_pow, ax, Nat.abs_ofNat] <;> linarith only [q1, q2, q3, q4, x1, x2, bb, b1, hb]

private theorem Conf_b4 {N H : ℝ} (hN : 0 ≤ N) (hH : 1 ≤ H) : 2 * N + N * H ≤ 6 * H ^ 2 * N ∧
    N + 2 * (N * H) ≤ 6 * H ^ 2 * N ∧ N + 2 * (N * H) * H + N * H ≤ 6 * H ^ 2 * N := by
  have m1 : N ≤ N * H := le_mul_of_one_le_right hN hH
  have m2 : N * H ≤ N * H * H := le_mul_of_one_le_right (by positivity) hH
  have e : 6 * H ^ 2 * N = 6 * (N * H * H) := by ring
  have e' : 2 * (N * H) * H = 2 * (N * H * H) := by ring
  rw [e, e']
  refine ⟨?_, ?_, ?_⟩ <;> linarith

theorem cPQ_bd {c : ℝ} (hc : 1 < c) : ∃ K, 1 ≤ K ∧ ∀ A A' : ℕ → ℝ, WS1 (2 * c) A → WS1 (2 * c) A' →
    ∀ p ∈ UU ((1 + c) / 2), |p.1 + p.2 ^ 2 - 1| ≤ 1 / 2 →
      Scaled.Bd1 (K * (wn1 (2 * c) A + wn1 (2 * c) A')) (cP A A') p ∧
      Scaled.Bd1 (K * (wn1 (2 * c) A + wn1 (2 * c) A')) (cQ A A') p := by
  obtain ⟨b, hb⟩ : ∃ b, b = (1 + c) / 2 := ⟨_, rfl⟩
  rw [← hb]
  have hb1 : 1 < b := by rw [hb]; linarith
  have hbc : b < c := by rw [hb]; linarith
  obtain ⟨H, hH⟩ : ∃ H, H = 32 * b ^ 2 := ⟨_, rfl⟩
  have hH1 : 1 ≤ H := by rw [hH]; nlinarith
  obtain ⟨E, hE⟩ : ∃ E, E = 1 + 1 / (c - b) := ⟨_, rfl⟩
  have hd : 0 < 1 / (c - b) := one_div_pos.2 (by linarith)
  have hE1 : 1 ≤ E := by rw [hE]; linarith
  refine ⟨6 * H ^ 2 * E, by
    have h1 : 1 ≤ H ^ 2 := one_le_pow₀ hH1
    have h2 : 1 ≤ H ^ 2 * E := one_le_mul_of_one_le_of_one_le h1 hE1
    linarith [mul_assoc 6 (H ^ 2) E],
    fun A A' hA hA' p hp hr => ?_⟩
  have n0 : ∀ B : ℕ → ℝ, 0 ≤ wn1 (2 * c) B := fun B => tsum_nonneg fun n => by positivity
  obtain ⟨T, hT⟩ : ∃ T, T = wn1 (2 * c) A + wn1 (2 * c) A' := ⟨_, rfl⟩
  have T1 : wn1 (2 * c) A ≤ T := by linarith [n0 A']
  have T2 : wn1 (2 * c) A' ≤ T := by linarith [n0 A]
  have T0 : 0 ≤ T := (n0 A).trans T1
  have hN : 0 ≤ E * T := by positivity
  -- all jets of the four series
  have J : ∀ a : Arr, WS c a → wn c a ≤ T → ∀ q ∈ box b, |ev a q| ≤ E * T ∧ |ev (Dy a) q| ≤ E * T ∧ |ev (Dz a) q| ≤ E * T := by
    intro a ha hw q hq
    have k1 := ev_abs_le ha (hq.1.le.trans hbc.le) (hq.2.le.trans hbc.le)
    obtain ⟨d1, d2⟩ := Dy_le (by linarith) hbc ha
    obtain ⟨d3, d4⟩ := Dz_le (by linarith) hbc ha
    have k2 := ev_abs_le d1 hq.1.le hq.2.le
    have k3 := ev_abs_le d3 hq.1.le hq.2.le
    have k4 : wn c a / (c - b) ≤ 1 / (c - b) * T := by rw [div_eq_inv_mul, one_div]; rw [one_div] at hd; gcongr
    have k5 : E * T = T + 1 / (c - b) * T := by rw [hE]; ring
    have k6 : 0 ≤ 1 / (c - b) * T := by positivity
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  have hp' := UU_mono hbc.le hp
  obtain ⟨a1, a2, a3⟩ := J _ (reA_le hc.le hA).1 ((reA_le hc.le hA).2.trans T1) p hp.1
  obtain ⟨b1, b2, b3⟩ := J _ (reA_le hc.le hA').1 ((reA_le hc.le hA').2.trans T2) _ hp.2.2
  obtain ⟨c1, c2, c3⟩ := J _ (imA_le hc.le hA).1 ((imA_le hc.le hA).2.trans T1) p hp.1
  obtain ⟨d1, d2, d3⟩ := J _ (imA_le hc.le hA').1 ((imA_le hc.le hA').2.trans T2) _ hp.2.2
  obtain ⟨j1, j2, j3, j4⟩ := Conf_jets hc.le hA hA' hp'
  obtain ⟨i1, i2, i3, i4, i5, i6, i7⟩ := Conf_b3 hb1.le hp.1.1.le hp.1.2.le (by linarith [(abs_le.1 hr).1] : 1 / 2 ≤ p.1 + p.2 ^ 2)
  rw [← hH] at i1 i2 i3 i4 i5 i6 i7
  rw [← hT]
  have e0 : 6 * H ^ 2 * E * T = 6 * H ^ 2 * (E * T) := by ring
  rw [e0]
  generalize E * T = N at *
  obtain ⟨m1, u1, u2⟩ := Conf_b4 hN hH1
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · have := abs_add_le (ev (reA A) p) (ev (reA A') (inv p))
    show |ev (reA A) p + ev (reA A') (inv p)| ≤ _
    have h3 : 0 ≤ N * H := mul_nonneg hN (zero_le_one.trans hH1)
    linarith only [this, a1, b1, m1, h3]
  · rw [j1]; exact (Conf_b1 hN a2 b2 b3 i1 i3).trans u1
  · rw [j2]; exact (Conf_b1 hN a3 b2 b3 i2 i4).trans u1
  · have h1 := abs_sub (ev (imA A) p) (ev (imA A') (inv p) * (p.1 + p.2 ^ 2)⁻¹)
    have h2 : |ev (imA A') (inv p) * (p.1 + p.2 ^ 2)⁻¹| ≤ N * H := by
      rw [abs_mul]; exact mul_le_mul d1 i5 (abs_nonneg _) hN
    show |ev (imA A) p - ev (imA A') (inv p) / (p.1 + p.2 ^ 2)| ≤ _
    rw [div_eq_mul_inv]
    linarith only [h1, h2, c1, m1, hN]
  · rw [j3]; exact (Conf_b2 hN c2 d2 d3 i1 i3 i5 d1 i6).trans u2
  · rw [j4]; exact (Conf_b2 hN c3 d2 d3 i2 i4 i5 d1 i7).trans u2

/-- Everything about the conformal map that is used in `scaledExistence_of_core`. -/
theorem conf_cut {c : ℝ} (hc : 1 < c) : ∃ δ K, 0 < δ ∧ δ ≤ 1 / 2 ∧ 1 ≤ K ∧ ∀ A A' : ℕ → ℝ,
    WS1 (2 * c) A → WS1 (2 * c) A' → ∃ P Q : Pt → ℝ, ContDiff ℝ ∞ P ∧ ContDiff ℝ ∞ Q ∧ ∀ p ∈ collar δ,
      P =ᶠ[𝓝 p] cP A A' ∧ Q =ᶠ[𝓝 p] cQ A A' ∧
      Scaled.Bd1 (K * (wn1 (2 * c) A + wn1 (2 * c) A')) P p ∧ Scaled.Bd1 (K * (wn1 (2 * c) A + wn1 (2 * c) A')) Q p ∧
      2 * dy P p = -dz Q p ∧ Q p + 2 * p.1 * dy Q p = dz P p := by
  obtain ⟨δ, h0, h1, hs⟩ := collar_sub hc
  obtain ⟨K, hK, H⟩ := cPQ_bd hc
  have hm : (1 + c) / 2 ≤ c := by linarith
  obtain ⟨θ, h2, -, h3, h4⟩ := exists_cut (isClosed_collar δ) (isOpen_UU c) (hs.trans (UU_mono hm))
  refine ⟨δ, K, h0, h1, hK, fun A A' hA hA' => ⟨_, _, cut_mul (isOpen_UU c) h2 h4 (cPQ_smooth hc.le hA hA').1,
    cut_mul (isOpen_UU c) h2 h4 (cPQ_smooth hc.le hA hA').2, fun p hp => ?_⟩⟩
  have e1 : (fun x => θ x * cP A A' x) =ᶠ[𝓝 p] cP A A' := (h3 p hp).mono fun x hx => by simp [hx]
  have e2 : (fun x => θ x * cQ A A' x) =ᶠ[𝓝 p] cQ A A' := (h3 p hp).mono fun x hx => by simp [hx]
  obtain ⟨b1, b2⟩ := H A A' hA hA' p (hs hp) (hp.2.trans h1)
  obtain ⟨r1, r2⟩ := cPQ_cr hc.le hA hA' (UU_mono hm (hs hp))
  refine ⟨e1, e2, ?_, ?_, ?_, ?_⟩
  · simpa only [Scaled.Bd1, dy, dz, e1.fderiv_eq, e1.eq_of_nhds] using b1
  · simpa only [Scaled.Bd1, dy, dz, e2.fderiv_eq, e2.eq_of_nhds] using b2
  · simpa only [dy, dz, e1.fderiv_eq, e2.fderiv_eq] using r1
  · simpa only [dy, dz, e1.fderiv_eq, e2.fderiv_eq, e2.eq_of_nhds] using r2

end ExB

end

end KerrPerfectFluid
