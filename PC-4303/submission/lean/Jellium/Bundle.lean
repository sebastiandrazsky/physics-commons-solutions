import Jellium.Defs

open MeasureTheory Set Filter Metric
open scoped Topology Real ContDiff
open Laplacian

namespace Jellium

/-! ### Spherical caps are connected -/

namespace BundleAux

/-- Moving along the normalized chord from `a` to `x` does not decrease the angle with `a`. -/
theorem cap_aux {n s t N : ℝ} (hn : 0 < n) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hs : s ≤ n ^ 2)
    (hs' : -n ^ 2 ≤ s) (hN : 0 < N)
    (hN2 : N ^ 2 = (1 - t) ^ 2 * n ^ 2 + t ^ 2 * n ^ 2 + 2 * t * (1 - t) * s) :
    s ≤ n / N * ((1 - t) * n ^ 2 + t * s) := by
  have hNn : N ≤ n := by
    have h1 : 0 ≤ t * (1 - t) * (n ^ 2 - s) :=
      mul_nonneg (mul_nonneg ht0 (by linarith)) (by linarith)
    have h2 : N ^ 2 ≤ n ^ 2 := by nlinarith
    exact (le_abs_self _).trans (abs_le_of_sq_le_sq h2 hn.le)
  have hqs : s ≤ (1 - t) * n ^ 2 + t * s := by nlinarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hN]
  rcases le_or_gt 0 ((1 - t) * n ^ 2 + t * s) with hq | hq
  · rcases le_or_gt 0 s with h0 | h0
    · nlinarith
    · nlinarith
  · have h0 : s < 0 := lt_of_le_of_lt hqs hq
    have h3 : 0 ≤ (1 - t) * (n ^ 4 - s ^ 2) * -((1 - t) * n ^ 2 + t * s + t * s) := by
      refine mul_nonneg (mul_nonneg (by linarith) ?_) ?_
      · nlinarith
      · nlinarith
    have h4 : (n * -((1 - t) * n ^ 2 + t * s)) ^ 2 ≤ (-s * N) ^ 2 := by
      rw [mul_pow, mul_pow, hN2]
      nlinarith
    have h5 : 0 ≤ -s * N := mul_nonneg (by linarith) hN.le
    have := (le_abs_self _).trans (abs_le_of_sq_le_sq h4 h5)
    linarith

end BundleAux

/-- Spherical caps are connected. -/
theorem isPreconnected_cap (n : ℝ) (a : E4) (ha : ‖a‖ = n) (ρ : ℝ) :
    IsPreconnected (sphere (0 : E4) n ∩ ball a ρ) := by
  rcases lt_or_ge (2 * n) ρ with hρ | hρ
  · have : sphere (0 : E4) n ∩ ball a ρ = sphere (0 : E4) n := by
      refine inter_eq_left.2 fun x hx => ?_
      rw [mem_sphere_zero_iff_norm] at hx
      rw [mem_ball, dist_eq_norm]
      calc ‖x - a‖ ≤ ‖x‖ + ‖a‖ := norm_sub_le _ _
        _ < ρ := by rw [hx, ha]; linarith
    rw [this]
    refine isPreconnected_sphere ?_ _ _
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  refine isPreconnected_of_forall a fun x hx => ?_
  obtain ⟨hxn, hxa⟩ := hx
  rw [mem_sphere_zero_iff_norm] at hxn
  rw [mem_ball, dist_eq_norm] at hxa
  have hn : 0 < n := by linarith [norm_nonneg (x - a)]
  set s : ℝ := inner ℝ a x with hs
  have hxa2 : ‖x - a‖ ^ 2 = 2 * n ^ 2 - 2 * s := by
    rw [norm_sub_sq_real, hxn, ha, hs, real_inner_comm]; ring
  have hs1 : s ≤ n ^ 2 := by nlinarith [sq_nonneg ‖x - a‖]
  have hs2 : -n ^ 2 < s := by nlinarith [norm_nonneg (x - a)]
  let y : ℝ → E4 := fun t => (1 - t) • a + t • x
  have hyc : Continuous y := by fun_prop
  have hy2 : ∀ t, ‖y t‖ ^ 2 = (1 - t) ^ 2 * n ^ 2 + t ^ 2 * n ^ 2 + 2 * t * (1 - t) * s := by
    intro t
    simp only [y]
    rw [norm_add_sq_real, norm_smul, norm_smul, mul_pow, mul_pow, hxn, ha, inner_smul_left,
      inner_smul_right, ← hs]
    simp only [Real.norm_eq_abs, sq_abs, conj_trivial]
    ring
  have hy0 : ∀ t ∈ Icc (0 : ℝ) 1, 0 < ‖y t‖ := by
    intro t ht
    refine lt_of_le_of_ne (norm_nonneg _) fun h => ?_
    have h1 := hy2 t
    rw [← h] at h1
    have h2 : 0 ≤ t * (1 - t) := mul_nonneg ht.1 (by linarith [ht.2])
    rcases h2.eq_or_lt with h3 | h3
    · nlinarith [sq_nonneg (2 * t - 1), sq_pos_of_pos hn]
    · nlinarith [mul_pos h3 (by linarith : 0 < s + n ^ 2), sq_nonneg ((2 * t - 1) * n)]
  let γ : ℝ → E4 := fun t => (n / ‖y t‖) • y t
  have hγc : ContinuousOn γ (Icc 0 1) :=
    (continuousOn_const.div hyc.norm.continuousOn fun t ht => (hy0 t ht).ne').smul
      hyc.continuousOn
  have hγn : ∀ t ∈ Icc (0 : ℝ) 1, ‖γ t‖ = n := by
    intro t ht
    simp only [γ]
    rw [norm_smul, Real.norm_of_nonneg (by have := hy0 t ht; positivity),
      div_mul_cancel₀ _ (hy0 t ht).ne']
  refine ⟨γ '' Icc 0 1, ?_, ⟨0, by simp, ?_⟩, ⟨1, by simp, ?_⟩, isPreconnected_Icc.image _ hγc⟩
  · rintro _ ⟨t, ht, rfl⟩
    refine ⟨mem_sphere_zero_iff_norm.2 (hγn t ht), ?_⟩
    rw [mem_ball, dist_eq_norm]
    refine lt_of_le_of_lt ?_ hxa
    refine (le_abs_self _).trans (abs_le_of_sq_le_sq ?_ (norm_nonneg _))
    have h1 : inner ℝ (γ t) a = n / ‖y t‖ * ((1 - t) * n ^ 2 + t * s) := by
      simp only [γ, y]
      rw [inner_smul_left, inner_add_left, inner_smul_left, inner_smul_left,
        real_inner_self_eq_norm_sq, ha, real_inner_comm, ← hs]
      simp
    rw [hxa2, norm_sub_sq_real, hγn t ht, ha, h1]
    have := BundleAux.cap_aux hn ht.1 ht.2 hs1 hs2.le (hy0 t ht) (hy2 t)
    linarith
  · simp [γ, y, ha, hn.ne']
  · simp [γ, y, hxn, hn.ne']

/-! ### Cocycles on simply connected spaces -/

namespace BundleAux

variable {G ι : Type*} [Group G]

/-- The bundle with fibre `G` defined by a constant cocycle. -/
noncomputable def cocycleCore [TopologicalSpace G] [DiscreteTopology G] {B : Type*}
    [TopologicalSpace B] (V : ι → Set B) (hV : ∀ i, IsOpen (V i)) (hcov : ∀ x, ∃ i, x ∈ V i)
    (h : ι → ι → G)
    (hcoc : ∀ i j k x, x ∈ V i → x ∈ V j → x ∈ V k → h j k * h i j = h i k) :
    FiberBundleCore ι B G where
  baseSet := V
  isOpen_baseSet := hV
  indexAt x := (hcov x).choose
  mem_baseSet_at x := (hcov x).choose_spec
  coordChange i j _ v := h i j * v
  coordChange_self i x hx v := by
    have := hcoc i i i x hx hx hx
    rw [mul_eq_left.1 this, one_mul]
  continuousOn_coordChange i j :=
    ((continuous_of_discreteTopology (f := fun v : G => h i j * v)).comp
      continuous_snd).continuousOn
  coordChange_comp i j k x hx v := by
    rw [← mul_assoc, hcoc i j k x hx.1.1 hx.1.2 hx.2]

/-- A constant cocycle over an open cover of a simply connected space is a coboundary (of locally
constant functions). -/
theorem cocycle_trivial_simplyConnected [TopologicalSpace G] [DiscreteTopology G] {B : Type*}
    [TopologicalSpace B] [SimplyConnectedSpace B] [LocallyPathConnectedSpace B]
    (V : ι → Set B) (hV : ∀ i, IsOpen (V i)) (hcov : ∀ x, ∃ i, x ∈ V i) (h : ι → ι → G)
    (hcoc : ∀ i j k x, x ∈ V i → x ∈ V j → x ∈ V k → h j k * h i j = h i k) :
    ∃ g : ι → B → G, (∀ i, ContinuousOn (g i) (V i)) ∧
      ∀ i j x, x ∈ V i → x ∈ V j → g j x = h i j * g i x := by
  let Z := cocycleCore V hV hcov h hcoc
  have cov : IsCoveringMap Z.proj := FiberBundle.isCoveringMap (F := G) (E := Z.Fiber)
  obtain ⟨b⟩ : Nonempty B := inferInstance
  obtain ⟨s, ⟨-, hs⟩, -⟩ := cov.existsUnique_continuousMap_lifts (ContinuousMap.id B) b
    (⟨b, (1 : G)⟩ : Z.TotalSpace) rfl
  have hs' : ∀ x, (s x).1 = x := fun x => congrFun hs x
  refine ⟨fun i x => (Z.localTriv i (s x)).2, fun i => ?_, fun i j x hi hj => ?_⟩
  · refine continuous_snd.comp_continuousOn
      ((Z.localTriv i).continuousOn_toFun.comp s.continuous.continuousOn fun x hx => ?_)
    change (s x).1 ∈ V i
    rw [hs' x]
    exact hx
  · let v : G := (s x).2
    change h (Z.indexAt (s x).1) j * v = h i j * (h (Z.indexAt (s x).1) i * v)
    rw [← mul_assoc, hcoc _ i j x ?_ hi hj]
    have := Z.mem_baseSet_at (s x).1
    rw [hs' x] at this ⊢
    exact this

/-- Two trivializations, on the complements of two points `p` and `q`, can be glued if the
complement of `{p, q}` is connected. -/
theorem cocycle_glue [TopologicalSpace G] [DiscreteTopology G] {X : Type*}
    [TopologicalSpace X] [T1Space X] {p q : X} (hpq : p ≠ q)
    (hconn : IsPreconnected ({p, q}ᶜ : Set X))
    (V : ι → Set X) (hV : ∀ i, IsOpen (V i)) (hcov : ∀ x, ∃ i, x ∈ V i) (h : ι → ι → G)
    (a b : ι → X → G) (ha : ∀ i, ContinuousOn (a i) (V i ∩ {p}ᶜ))
    (hb : ∀ i, ContinuousOn (b i) (V i ∩ {q}ᶜ))
    (ha' : ∀ i j x, x ≠ p → x ∈ V i → x ∈ V j → a j x = h i j * a i x)
    (hb' : ∀ i j x, x ≠ q → x ∈ V i → x ∈ V j → b j x = h i j * b i x) :
    ∃ g : ι → X → G, (∀ i, ContinuousOn (g i) (V i)) ∧
      ∀ i j x, x ∈ V i → x ∈ V j → g j x = h i j * g i x := by
  classical
  have hac : ∀ i x, x ∈ V i → x ≠ p → ContinuousAt (a i) x := fun i x hx hxp =>
    (ha i).continuousAt (((hV i).inter isOpen_compl_singleton).mem_nhds ⟨hx, hxp⟩)
  have hbc : ∀ i x, x ∈ V i → x ≠ q → ContinuousAt (b i) x := fun i x hx hxq =>
    (hb i).continuousAt (((hV i).inter isOpen_compl_singleton).mem_nhds ⟨hx, hxq⟩)
  choose idx hidx using hcov
  let c : X → G := fun x => (a (idx x) x)⁻¹ * b (idx x) x
  have hc : ∀ i x, x ∈ V i → x ≠ p → x ≠ q → b i x = a i x * c x := by
    intro i x hx hxp hxq
    simp only [c]
    rw [ha' i (idx x) x hxp hx (hidx x), hb' i (idx x) x hxq hx (hidx x)]
    group
  have hcc : ContinuousOn c ({p, q}ᶜ : Set X) := by
    intro x hx
    have hxp : x ≠ p := fun h => hx (by simp [h])
    have hxq : x ≠ q := fun h => hx (by simp [h])
    have h1 : ContinuousAt (fun y => (a (idx x) y)⁻¹ * b (idx x) y) x :=
      (continuous_of_discreteTopology (f := fun v : G × G => v.1⁻¹ * v.2)).continuousAt.comp
        ((hac _ x (hidx x) hxp).prodMk (hbc _ x (hidx x) hxq))
    refine (h1.congr ?_).continuousWithinAt
    filter_upwards [(hV (idx x)).mem_nhds (hidx x), isOpen_compl_singleton.mem_nhds hxp,
      isOpen_compl_singleton.mem_nhds hxq] with y hy hyp hyq
    rw [hc _ y hy hyp hyq]
    group
  obtain ⟨c₀, hc₀⟩ : ∃ c₀, ∀ x, x ≠ p → x ≠ q → c x = c₀ := by
    rcases ({p, q}ᶜ : Set X).eq_empty_or_nonempty with h0 | ⟨x₀, hx₀⟩
    · refine ⟨1, fun x hxp hxq => ?_⟩
      have : x ∈ ({p, q}ᶜ : Set X) := by simp [hxp, hxq]
      rw [h0] at this
      exact this.elim
    · exact ⟨c x₀, fun x hxp hxq => hconn.constant hcc (by simp [hxp, hxq]) hx₀⟩
  refine ⟨fun i x => if x = p then b i x else a i x * c₀, fun i x hx => ?_,
    fun i j x hi hj => ?_⟩
  · refine ContinuousAt.continuousWithinAt ?_
    by_cases hxp : x = p
    · have hxq : x ≠ q := hxp ▸ hpq
      refine (hbc i x hx hxq).congr ?_
      filter_upwards [(hV i).mem_nhds hx, isOpen_compl_singleton.mem_nhds hxq] with y hy hyq
      split_ifs with hyp
      · rfl
      · rw [hc i y hy hyp hyq, hc₀ y hyp hyq]
    · have h1 : ContinuousAt (fun y => a i y * c₀) x :=
        (continuous_of_discreteTopology (f := fun v : G => v * c₀)).continuousAt.comp
          (hac i x hx hxp)
      refine h1.congr ?_
      filter_upwards [isOpen_compl_singleton.mem_nhds hxp] with y hyp
      exact (ite_eq_right hyp).symm
  · by_cases hxp : x = p
    · simp only [ite_eq_left hxp]
      exact hb' i j x (hxp ▸ hpq) hi hj
    · simp only [ite_eq_right hxp]
      rw [ha' i j x hxp hi hj, mul_assoc]

/-! ### The unit 3-sphere -/

/-- The unit 3-sphere. -/
abbrev S3 := sphere (0 : E4) 1

local instance : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩

/-- Inverse stereographic projection from `v`. -/
noncomputable def ster (v : S3) : E3 → S3 := (stereographic' 3 v).symm

theorem ster_continuous (v : S3) : Continuous (ster v) := by
  have := (stereographic' 3 v).continuousOn_symm
  rwa [stereographic'_target, continuousOn_univ] at this

theorem ster_ne (v : S3) (ξ : E3) : ster v ξ ≠ v := by
  have := (stereographic' 3 v).map_target (x := ξ) (by simp)
  rwa [stereographic'_source] at this

theorem ster_left (v x : S3) (hx : x ≠ v) : ster v (stereographic' 3 v x) = x :=
  (stereographic' 3 v).left_inv (by simpa using hx)

theorem isPreconnected_compl_pair (p q : S3) (hpq : p ≠ q) :
    IsPreconnected ({p, q}ᶜ : Set S3) := by
  have h1 : IsPreconnected ({stereographic' 3 p q}ᶜ : Set E3) := by
    refine (isConnected_compl_singleton_of_one_lt_rank ?_ _).isPreconnected
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  have h2 : ({p, q}ᶜ : Set S3) = ster p '' {stereographic' 3 p q}ᶜ := by
    ext x
    simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or, mem_image]
    constructor
    · rintro ⟨hp, hq⟩
      refine ⟨stereographic' 3 p x, fun h => hq ?_, ster_left p x hp⟩
      rw [← ster_left p x hp, h, ster_left p q hpq.symm]
    · rintro ⟨ξ, hξ, rfl⟩
      refine ⟨ster_ne p ξ, fun h => hξ ?_⟩
      rw [← h]
      exact ((stereographic' 3 p).right_inv (by simp)).symm
  rw [h2]
  exact h1.image _ (ster_continuous p).continuousOn

theorem cocycle_trivial_compl_point [TopologicalSpace G] [DiscreteTopology G] (v : S3)
    (V : ι → Set S3) (hV : ∀ i, IsOpen (V i)) (hcov : ∀ x, ∃ i, x ∈ V i) (h : ι → ι → G)
    (hcoc : ∀ i j k x, x ∈ V i → x ∈ V j → x ∈ V k → h j k * h i j = h i k) :
    ∃ g : ι → S3 → G, (∀ i, ContinuousOn (g i) (V i ∩ {v}ᶜ)) ∧
      ∀ i j x, x ≠ v → x ∈ V i → x ∈ V j → g j x = h i j * g i x := by
  obtain ⟨g, hg, hg'⟩ := cocycle_trivial_simplyConnected (fun i => ster v ⁻¹' V i)
    (fun i => (hV i).preimage (ster_continuous v)) (fun ξ => hcov (ster v ξ)) h
    (fun i j k ξ => hcoc i j k (ster v ξ))
  refine ⟨fun i x => g i (stereographic' 3 v x), fun i => ?_, fun i j x hx hi hj => ?_⟩
  · refine (hg i).comp ((stereographic' 3 v).continuousOn.mono ?_) ?_
    · rw [stereographic'_source]; exact inter_subset_right
    · intro x hx
      rw [mem_preimage, ster_left v x hx.2]
      exact hx.1
  · refine hg' i j _ ?_ ?_ <;> rw [mem_preimage, ster_left v x hx] <;> assumption

/-- On the unit sphere, constant cocycles are coboundaries of locally constant functions. -/
theorem cocycle_trivial_S3 [TopologicalSpace G] [DiscreteTopology G]
    (V : ι → Set S3) (hV : ∀ i, IsOpen (V i)) (hcov : ∀ x, ∃ i, x ∈ V i) (h : ι → ι → G)
    (hcoc : ∀ i j k x, x ∈ V i → x ∈ V j → x ∈ V k → h j k * h i j = h i k) :
    ∃ g : ι → S3 → G, (∀ i, ContinuousOn (g i) (V i)) ∧
      ∀ i j x, x ∈ V i → x ∈ V j → g j x = h i j * g i x := by
  let p : S3 := ⟨EuclideanSpace.single 0 1, by simp⟩
  have hp : p ≠ -p := ne_neg_of_mem_unit_sphere ℝ p
  obtain ⟨a, ha, ha'⟩ := cocycle_trivial_compl_point p V hV hcov h hcoc
  obtain ⟨b, hb, hb'⟩ := cocycle_trivial_compl_point (-p) V hV hcov h hcoc
  exact cocycle_glue hp (isPreconnected_compl_pair _ _ hp) V hV hcov h a b ha hb ha' hb'

end BundleAux

/-- A cocycle with values in a discrete group over an open cover of a 3-sphere by connected sets
is a coboundary, because the 3-sphere is simply connected. -/
theorem sphere_cocycle_trivial {G ι : Type*} [Group G] (n : ℝ) (hn : 0 < n) (U : ι → Set E4)
    (hU : ∀ i, IsOpen (U i)) (hconn : ∀ i, IsPreconnected (sphere (0 : E4) n ∩ U i))
    (hcov : sphere (0 : E4) n ⊆ ⋃ i, U i) (h : ι → ι → G)
    (hcoc : ∀ i j k, (sphere (0 : E4) n ∩ U i ∩ U j ∩ U k).Nonempty → h j k * h i j = h i k) :
    ∃ f : ι → G, ∀ i j, (sphere (0 : E4) n ∩ U i ∩ U j).Nonempty → h i j = (f j)⁻¹ * f i := by
  classical
  let _ : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  let ψ : BundleAux.S3 → E4 := fun x => n • (x : E4)
  have hψ : Topology.IsInducing ψ :=
    (Homeomorph.smulOfNeZero n hn.ne').isInducing.comp Topology.IsInducing.subtypeVal
  have hψS : ∀ x, ψ x ∈ sphere (0 : E4) n := fun x => by
    rw [mem_sphere_zero_iff_norm]
    simp only [ψ]
    rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg hn.le]
  have hψs : ∀ y ∈ sphere (0 : E4) n, ∃ x, ψ x = y := fun y hy => by
    rw [mem_sphere_zero_iff_norm] at hy
    refine ⟨⟨n⁻¹ • y, ?_⟩, smul_inv_smul₀ hn.ne' y⟩
    rw [mem_sphere_zero_iff_norm, norm_smul, hy, Real.norm_of_nonneg (inv_nonneg.2 hn.le),
      inv_mul_cancel₀ hn.ne']
  have hVc : ∀ i, IsPreconnected (ψ ⁻¹' U i) := fun i => by
    rw [← hψ.isPreconnected_image]
    convert hconn i using 1
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨hψS x, hx⟩
    · rintro ⟨hy, hyU⟩
      obtain ⟨x, rfl⟩ := hψs y hy
      exact ⟨x, hyU, rfl⟩
  obtain ⟨g, hg, hg'⟩ := BundleAux.cocycle_trivial_S3 (fun i => ψ ⁻¹' U i)
    (fun i => (hU i).preimage hψ.continuous) (fun x => by simpa using hcov (hψS x)) h
    (fun i j k x hi hj hk => hcoc i j k ⟨ψ x, ⟨⟨hψS x, hi⟩, hj⟩, hk⟩)
  refine ⟨fun i => if hi : (ψ ⁻¹' U i).Nonempty then (g i hi.some)⁻¹ else 1, fun i j hij => ?_⟩
  obtain ⟨y, ⟨hy, hi⟩, hj⟩ := hij
  obtain ⟨x, rfl⟩ := hψs y hy
  have hi' : (ψ ⁻¹' U i).Nonempty := ⟨x, hi⟩
  have hj' : (ψ ⁻¹' U j).Nonempty := ⟨x, hj⟩
  simp only [dite_eq_left hi', dite_eq_left hj', inv_inv]
  rw [(hVc i).constant (hg i) hi'.some_mem hi, (hVc j).constant (hg j) hj'.some_mem hj,
    hg' i j x hi hj, mul_inv_cancel_right]

end Jellium
