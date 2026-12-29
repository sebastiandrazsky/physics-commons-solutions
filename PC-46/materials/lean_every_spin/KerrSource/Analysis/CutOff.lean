import KerrSource.Analysis.Evaluation

/-! # Cut-offs: from functions near the closed ball to smooth functions on the plane -/

open scoped ContDiff Topology

namespace KerrPerfectFluid

variable [Spin]

noncomputable section

namespace ExB

theorem exists_cut {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {K U : Set E}
    (hK : IsClosed K) (hU : IsOpen U) (h : K ⊆ U) :
    ∃ θ : E → ℝ, ContDiff ℝ ∞ θ ∧ (∀ x, 0 ≤ θ x ∧ θ x ≤ 1) ∧ (∀ x ∈ K, ∀ᶠ y in 𝓝 x, θ y = 1) ∧ tsupport θ ⊆ U := by
  obtain ⟨W, hW, hKW, hWU⟩ := normal_exists_closure_subset hK hU h
  obtain ⟨V, hV, hKV, hVW⟩ := normal_exists_closure_subset hK hW hKW
  obtain ⟨θ, h1, h2, h3, h4⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤) hW isClosed_closure hVW
  refine ⟨θ, h1, fun x => h2 ⟨x, rfl⟩, fun x hx => ?_, ?_⟩
  · exact Filter.eventually_of_mem (hV.mem_nhds (hKV hx)) fun y hy => (h4 y).1 (subset_closure hy)
  · rw [tsupport, h3]; exact hWU

theorem cut_mul {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set E} (hU : IsOpen U) {θ f : E → ℝ}
    (hθ : ContDiff ℝ ∞ θ) (hs : tsupport θ ⊆ U) (hf : ContDiffOn ℝ ∞ f U) : ContDiff ℝ ∞ (fun x => θ x * f x) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ U
  · exact hθ.contDiffAt.mul (hf.contDiffAt (hU.mem_nhds hx))
  · have h0 : θ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.1 fun h => hx (hs h)
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [h0] with y hy
    simp [hy]

theorem isOpen_box (c : ℝ) : IsOpen (box c) :=
  (isOpen_lt (f := fun p : Pt => |p.1|) (by fun_prop) continuous_const).inter
    (isOpen_lt (f := fun p : Pt => |p.2|) (by fun_prop) continuous_const)

theorem ball_sub {c : ℝ} (hc : 1 < c) : ball ⊆ box c := by
  rintro p ⟨h1, h2⟩
  have h3 : p.1 ≤ 1 := by nlinarith [sq_nonneg p.2]
  have h4 : |p.2| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by nlinarith)
  exact ⟨by rw [abs_of_nonneg h1]; linarith, by linarith⟩

/-- A field, cut off. -/
theorem field_cut {c : ℝ} (hc : 1 < c) {a : Arr} (ha : WS c a) :
    ∃ f : Pt → ℝ, ContDiff ℝ ∞ f ∧ (∀ p ∈ box ((1 + c) / 2), f p = ev a p) ∧ ∀ p, |f p| ≤ wn c a := by
  have hK : IsClosed {p : Pt | |p.1| ≤ (1 + c) / 2 ∧ |p.2| ≤ (1 + c) / 2} :=
    (isClosed_le (f := fun p : Pt => |p.1|) (by fun_prop) continuous_const).inter
      (isClosed_le (f := fun p : Pt => |p.2|) (by fun_prop) continuous_const)
  obtain ⟨θ, h1, h2, h3, h4⟩ := exists_cut hK (isOpen_box c)
    (fun p hp => ⟨by linarith [hp.1], by linarith [hp.2]⟩)
  refine ⟨fun p => θ p * ev a p, cut_mul (isOpen_box c) h1 h4 (contDiffOn_ev ha), fun p hp => ?_, fun p => ?_⟩
  · have := (h3 p ⟨hp.1.le, hp.2.le⟩).self_of_nhds
    simp [this]
  · by_cases hp : p ∈ box c
    · rw [abs_mul, abs_of_nonneg (h2 p).1]
      exact (mul_le_of_le_one_left (abs_nonneg _) (h2 p).2).trans (ev_abs_le ha hp.1.le hp.2.le)
    · have : θ p = 0 := by
        by_contra h
        exact hp (h4 (subset_tsupport θ h))
      simp only [this, zero_mul, abs_zero]
      exact Ev_wn_nonneg (by linarith) a

theorem Cut_germ {c1 c2 : ℝ} (h : c1 < c2) {a : Arr} (ha : WS c2 a) {f : Pt → ℝ} (hf : ∀ p ∈ box c1, f p = ev a p) :
    (∀ p ∈ box c1, dy f p = ev (Dy a) p) ∧ ∀ p ∈ box c1, dz f p = ev (Dz a) p := by
  have key : ∀ p ∈ box c1, fderiv ℝ f p = fderiv ℝ (ev a) p := fun p hp =>
    Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem ((isOpen_box c1).mem_nhds hp) hf)
  constructor <;> intro p hp
  · rw [← dy_ev ha ⟨hp.1.trans h, hp.2.trans h⟩, dy, dy, key p hp]
  · rw [← dz_ev ha ⟨hp.1.trans h, hp.2.trans h⟩, dz, dz, key p hp]

theorem Cut_bd1 {c1 c2 M : ℝ} (h0 : 0 < c1) (h : c1 < c2) {a : Arr} (ha : WS c2 a) {f : Pt → ℝ}
    (hf : ∀ p ∈ box c1, f p = ev a p) (h1 : wn c2 a ≤ M) (h2 : wn c2 a / (c2 - c1) ≤ M) :
    ∀ p ∈ box c1, Scaled.Bd1 M f p := by
  intro p hp
  refine ⟨?_, ?_, ?_⟩
  · rw [hf p hp]
    exact (ev_abs_le ha (hp.1.trans h).le (hp.2.trans h).le).trans h1
  · rw [(Cut_germ h ha hf).1 p hp]
    exact (ev_abs_le (Dy_le h0 h ha).1 hp.1.le hp.2.le).trans ((Dy_le h0 h ha).2.trans h2)
  · rw [(Cut_germ h ha hf).2 p hp]
    exact (ev_abs_le (Dz_le h0 h ha).1 hp.1.le hp.2.le).trans ((Dz_le h0 h ha).2.trans h2)

/-- Bounds of all derivatives of order at most two. -/
theorem field_bd {c : ℝ} (hc : 1 < c) : ∃ K, 1 ≤ K ∧ ∀ a : Arr, WS c a → ∀ f : Pt → ℝ,
    (∀ p ∈ box ((1 + c) / 2), f p = ev a p) → ∀ p ∈ box ((1 + c) / 2),
      Scaled.Bd1 (K * wn c a) f p ∧ Scaled.Bd1 (K * wn c a) (dy f) p ∧ Scaled.Bd1 (K * wn c a) (dz f) p := by
  obtain ⟨h, hh⟩ : ∃ h, h = (c - 1) / 4 := ⟨_, rfl⟩
  have hp0 : 0 < h := by rw [hh]; linarith
  have hi : 0 < h⁻¹ := inv_pos.2 hp0
  have hi2 : 0 < h⁻¹ * h⁻¹ := mul_pos hi hi
  refine ⟨1 + h⁻¹ + h⁻¹ * h⁻¹, by linarith, fun a ha f hf p hp => ?_⟩
  have c0 : 0 < (1 + c) / 2 := by linarith
  have c1 : (1 + c) / 2 < (1 + c) / 2 + h := by linarith
  have c2 : (1 + c) / 2 + h < c := by rw [hh]; linarith
  have e1 : (1 + c) / 2 + h - (1 + c) / 2 = h := by ring
  have e2 : c - ((1 + c) / 2 + h) = h := by rw [hh]; ring
  have hN : 0 ≤ wn c a := Ev_wn_nonneg (by linarith) a
  have m1 : 0 ≤ h⁻¹ * wn c a := by positivity
  have m2 : 0 ≤ h⁻¹ * h⁻¹ * wn c a := by positivity
  have ha' := Ev_WS_mono (c0.trans c1).le c2.le ha
  have hy := Dy_le (c0.trans c1) c2 ha
  have hz := Dz_le (c0.trans c1) c2 ha
  rw [e2, div_eq_inv_mul (wn c a)] at hy hz
  have G := Cut_germ c1 ha'.1 hf
  have d : ∀ x, x ≤ h⁻¹ * wn c a → x / h ≤ h⁻¹ * h⁻¹ * wn c a := fun x hx => by
    rw [div_eq_inv_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left hx hi.le
  refine ⟨Cut_bd1 c0 c1 ha'.1 hf ?_ ?_ p hp, Cut_bd1 c0 c1 hy.1 G.1 ?_ ?_ p hp, Cut_bd1 c0 c1 hz.1 G.2 ?_ ?_ p hp⟩
  · linarith [ha'.2]
  · rw [e1, div_eq_inv_mul (wn _ a)]
    linarith [mul_le_mul_of_nonneg_left ha'.2 hi.le]
  · linarith [hy.2]
  · rw [e1]; linarith [d _ hy.2]
  · linarith [hz.2]
  · rw [e1]; linarith [d _ hz.2]

/-! One variable: the array with a single row. -/

def Cut_arr (l : ℕ → ℝ) : Arr := fun q => if q.2 = 0 then l q.1 else 0
def Cut_D (l : ℕ → ℝ) : ℕ → ℝ := fun n => (n + 1) * l (n + 1)

theorem Cut_inj : Function.Injective fun n : ℕ => (n, 0) := fun a b h => by simpa using h

theorem Cut_arr_zero (l : ℕ → ℝ) (q : ℕ × ℕ) (hq : q ∉ Set.range fun n : ℕ => (n, 0)) : Cut_arr l q = 0 := by
  obtain ⟨i, j⟩ := q
  have : j ≠ 0 := by rintro rfl; exact hq ⟨i, rfl⟩
  simp [Cut_arr, this]

theorem Cut_WS {r : ℝ} {l : ℕ → ℝ} : WS r (Cut_arr l) ↔ WS1 r l := by
  rw [WS, WS1, ← Cut_inj.summable_iff fun q hq => by rw [Cut_arr_zero l q hq]; simp]
  simp [Function.comp_def, Cut_arr]

theorem Cut_wn (r : ℝ) (l : ℕ → ℝ) : wn r (Cut_arr l) = wn1 r l := by
  rw [wn, wn1, ← Cut_inj.tsum_eq]
  · simp [Cut_arr]
  · intro q hq
    by_contra h
    exact hq (by simp [Cut_arr_zero l q h])

theorem Cut_ev (l : ℕ → ℝ) (x : ℝ) : ev (Cut_arr l) (x, 0) = ev1 l x := by
  rw [ev, ev1, ← Cut_inj.tsum_eq]
  · simp [Cut_arr]
  · intro q hq
    by_contra h
    exact hq (by simp [Cut_arr_zero l q h])

theorem Cut_Dy (l : ℕ → ℝ) : Dy (Cut_arr l) = Cut_arr (Cut_D l) := by
  funext ⟨i, j⟩
  by_cases h : j = 0 <;> simp [Dy, Cut_arr, Cut_D, h]

theorem Cut_ev1_le {r : ℝ} {l : ℕ → ℝ} (hl : WS1 r l) {x : ℝ} (hx : |x| ≤ r) : |ev1 l x| ≤ wn1 r l := by
  rw [← Cut_ev, ← Cut_wn]
  exact ev_abs_le (Cut_WS.2 hl) hx (by simpa using (abs_nonneg x).trans hx)

theorem Cut_D_le {r r' : ℝ} (h0 : 0 < r') (h : r' < r) {l : ℕ → ℝ} (hl : WS1 r l) :
    WS1 r' (Cut_D l) ∧ wn1 r' (Cut_D l) ≤ wn1 r l / (r - r') := by
  have := Dy_le h0 h (Cut_WS.2 hl)
  rwa [Cut_Dy, Cut_WS, Cut_wn, Cut_wn] at this

theorem Cut_box {r x : ℝ} (hx : |x| < r) : ((x, 0) : Pt) ∈ box r :=
  ⟨hx, by simpa using (abs_nonneg x).trans_lt hx⟩

theorem Cut_deriv {r : ℝ} {l : ℕ → ℝ} (hl : WS1 r l) {x : ℝ} (hx : |x| < r) :
    HasDerivAt (ev1 l) (ev1 (Cut_D l) x) x := by
  have h1 := hasFDerivAt_ev (Cut_WS.2 hl) (Cut_box hx)
  have h2 : HasDerivAt (fun x : ℝ => ((x, 0) : Pt)) (1, 0) x := (hasDerivAt_id x).prodMk (hasDerivAt_const x 0)
  have h3 := h1.comp_hasDerivAt x h2
  rw [Cut_Dy] at h3
  simpa [Function.comp_def, Cut_ev] using h3

theorem Cut_contDiffOn {r : ℝ} {l : ℕ → ℝ} (hl : WS1 r l) : ContDiffOn ℝ ∞ (ev1 l) {x | |x| < r} := by
  have h1 := (contDiffOn_ev (Cut_WS.2 hl)).comp (s := {x : ℝ | |x| < r}) (f := fun x : ℝ => ((x, 0) : Pt))
    (contDiff_id.prodMk contDiff_const).contDiffOn fun x hx => Cut_box hx
  simpa [Function.comp_def, Cut_ev] using h1

/-- A law, cut off. -/
theorem law_cut {r : ℝ} (hr : 0 < r) : ∃ K, 1 ≤ K ∧ ∀ l : ℕ → ℝ, WS1 r l →
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ (∀ x, |x| < 2 * r / 3 → f x = ev1 l x) ∧
      ∀ s, |f s| ≤ K * wn1 r l ∧ |deriv f s| ≤ K * wn1 r l ∧ |deriv (deriv f) s| ≤ K * wn1 r l := by
  have hK : IsClosed {x : ℝ | |x| ≤ 2 * r / 3} := isClosed_le (by fun_prop) continuous_const
  have hU : IsOpen {x : ℝ | |x| < 5 * r / 6} := isOpen_lt (by fun_prop) continuous_const
  obtain ⟨θ, h1, h2, h3, h4⟩ := exists_cut hK hU fun x (hx : |x| ≤ 2 * r / 3) => by
    show |x| < 5 * r / 6
    linarith
  have cs : HasCompactSupport θ := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℝ) (5 * r / 6)) fun x hx => ?_
    have : |x| < 5 * r / 6 := h4 (subset_tsupport θ hx)
    simpa using this.le
  have s1 : ContDiff ℝ ∞ (deriv θ) := ((contDiff_infty_iff_deriv (𝕜 := ℝ)).1 h1).2
  have s2 : ContDiff ℝ ∞ (deriv (deriv θ)) := ((contDiff_infty_iff_deriv (𝕜 := ℝ)).1 s1).2
  obtain ⟨M1, hM1⟩ := s1.continuous.bounded_above_of_compact_support cs.deriv
  obtain ⟨M2, hM2⟩ := s2.continuous.bounded_above_of_compact_support cs.deriv.deriv
  simp only [Real.norm_eq_abs] at hM1 hM2
  have p1 : 0 ≤ M1 := (abs_nonneg _).trans (hM1 0)
  have p2 : 0 ≤ M2 := (abs_nonneg _).trans (hM2 0)
  obtain ⟨t, ht⟩ : ∃ t, t = 12 / r := ⟨_, rfl⟩
  have t0 : 0 < t := by rw [ht]; positivity
  have r1 : 0 < 11 * r / 12 := by positivity
  have r2 : 11 * r / 12 < r := by linarith
  have r3 : 0 < 5 * r / 6 := by positivity
  have r4 : 5 * r / 6 < 11 * r / 12 := by linarith
  have e1 : ∀ x, x / (r - 11 * r / 12) = t * x := fun x => by rw [ht]; field_simp; ring
  have e2 : ∀ x, x / (11 * r / 12 - 5 * r / 6) = t * x := fun x => by rw [ht]; field_simp; ring
  refine ⟨1 + M1 + t + M2 + 2 * M1 * t + t * t, ?_, fun l hl => ?_⟩
  · have : 0 ≤ M1 * t := by positivity
    nlinarith [mul_pos t0 t0]
  have d1 := Cut_D_le r1 r2 hl
  have d2 := Cut_D_le r3 r4 d1.1
  rw [e1] at d1
  rw [e2] at d2
  have hN : 0 ≤ wn1 r l := by rw [← Cut_wn]; exact Ev_wn_nonneg hr.le _
  have d3 : wn1 (5 * r / 6) (Cut_D (Cut_D l)) ≤ t * t * wn1 r l := by
    rw [mul_assoc]; exact d2.2.trans (mul_le_mul_of_nonneg_left d1.2 t0.le)
  obtain ⟨N, hNe⟩ : ∃ N, N = wn1 r l := ⟨_, rfl⟩
  rw [← hNe] at hN d1 d3 ⊢
  have q1 : 0 ≤ M1 * N := by positivity
  have q2 : 0 ≤ t * N := by positivity
  have q3 : 0 ≤ M2 * N := by positivity
  have q4 : 0 ≤ M1 * t * N := by positivity
  have q5 : 0 ≤ t * t * N := by positivity
  refine ⟨fun x => θ x * ev1 l x, cut_mul hU h1 h4 ((Cut_contDiffOn hl).mono fun x (hx : |x| < 5 * r / 6) => ?_),
    fun x hx => ?_, fun x => ?_⟩
  · show |x| < r
    linarith
  · have := (h3 x hx.le).self_of_nhds
    simp [this]
  by_cases hx : |x| < 5 * r / 6
  · have g1 : ∀ y, |y| < 5 * r / 6 →
        HasDerivAt (fun x => θ x * ev1 l x) (deriv θ y * ev1 l y + θ y * ev1 (Cut_D l) y) y := fun y hy =>
      ((h1.differentiable (by simp)) y).hasDerivAt.mul (Cut_deriv hl (by linarith))
    have g2 : HasDerivAt (fun y => deriv θ y * ev1 l y + θ y * ev1 (Cut_D l) y)
        (deriv (deriv θ) x * ev1 l x + deriv θ x * ev1 (Cut_D l) x
          + (deriv θ x * ev1 (Cut_D l) x + θ x * ev1 (Cut_D (Cut_D l)) x)) x :=
      (((s1.differentiable (by simp)) x).hasDerivAt.mul (Cut_deriv hl (by linarith))).add
        (((h1.differentiable (by simp)) x).hasDerivAt.mul (Cut_deriv d1.1 (by linarith)))
    have g3 : deriv (fun x => θ x * ev1 l x) =ᶠ[𝓝 x] fun y => deriv θ y * ev1 l y + θ y * ev1 (Cut_D l) y :=
      Filter.eventually_of_mem (hU.mem_nhds hx) fun y hy => (g1 y hy).deriv
    rw [g3.deriv_eq, g2.deriv, (g1 x hx).deriv]
    have b0 : |ev1 l x| ≤ N := hNe ▸ Cut_ev1_le hl (by linarith)
    have b1 : |ev1 (Cut_D l) x| ≤ t * N := (Cut_ev1_le d1.1 (by linarith)).trans d1.2
    have b2 : |ev1 (Cut_D (Cut_D l)) x| ≤ t * t * N := (Cut_ev1_le d2.1 hx.le).trans d3
    have a0 : |θ x| ≤ 1 := by rw [abs_of_nonneg (h2 x).1]; exact (h2 x).2
    have mm : ∀ {u v A B : ℝ}, |u| ≤ A → |v| ≤ B → |u * v| ≤ A * B := fun hu hv => by
      rw [abs_mul]; exact mul_le_mul hu hv (abs_nonneg _) ((abs_nonneg _).trans hu)
    have k0 := mm a0 b0
    have k1 := mm (hM1 x) b0
    have k2 := mm a0 b1
    have k3 := mm (hM2 x) b0
    have k4 := mm (hM1 x) b1
    have k5 := mm a0 b2
    refine ⟨?_, ?_, ?_⟩
    · linarith
    · refine (abs_add_le _ _).trans ?_
      linarith
    · refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) (abs_add_le _ _)).trans ?_)
      linarith
  · have z0 : θ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.1 fun h => hx (h4 h)
    have z1 : (fun x => θ x * ev1 l x) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [z0] with y hy
      simp [hy]
    have z2 := z1.deriv
    have hR : 0 ≤ (1 + M1 + t + M2 + 2 * M1 * t + t * t) * N := by positivity
    rw [z2.deriv_eq, z1.deriv_eq, z1.self_of_nhds]
    simpa using hR

end ExB

end

end KerrPerfectFluid
