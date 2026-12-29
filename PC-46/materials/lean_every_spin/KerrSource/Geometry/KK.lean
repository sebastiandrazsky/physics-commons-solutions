import KerrSource.Geometry.Frame

/-! The frame lemma in frame components, and the Ricci tensor of the reduced (cylindrical) metric. -/

open scoped BigOperators Matrix

namespace KerrPerfectFluid

/-- Frame form of `ricci_frame`: connection matrices `Ah a` along the frame vectors, frame derivatives `DA b a`
of `Ah a`, structure functions `cc e a b`. -/
theorem ricci_frame' {g G E Ei : Space → Components} {Ah : Fin 4 → Space → Components} {x : Space}
    {DA : Fin 4 → Fin 4 → Components} {cc : Fin 4 → Fin 4 → Fin 4 → ℝ}
    (hg : ∀ᶠ y in nhds x, g y = (E y)ᵀ * G y * E y)
    (hGs : ∀ᶠ y in nhds x, (G y)ᵀ = G y) (hGd : ∀ᶠ y in nhds x, IsUnit (G y).det)
    (hi : ∀ᶠ y in nhds x, Ei y * E y = 1)
    (hE1 : ∀ᶠ y in nhds x, DM E y) (hG1 : ∀ᶠ y in nhds x, DM G y)
    (hEi : DM Ei x) (hA : ∀ a, DM (Ah a) x) (hE2 : ∀ i, DM (fun y => dM i E y) x)
    (hdd : ∀ i j, dM i (fun y => dM j E y) x = dM j (fun y => dM i E y) x)
    (hcompat : ∀ᶠ y in nhds x, ∀ i, dM i G y = ∑ a, E y a i • ((Ah a y)ᵀ * G y + G y * Ah a y))
    (htor : ∀ᶠ y in nhds x, ∀ i j a, ((∑ b, E y b i • Ah b y) * E y + dM i E y) a j
      = ((∑ b, E y b j • Ah b y) * E y + dM j E y) a i)
    (hDA : ∀ i a, dM i (Ah a) x = ∑ b, E x b i • DA b a)
    (hcc : ∀ i j a, dM i E x a j - dM j E x a i = - ∑ b, ∑ c, E x b i * E x c j * cc a b c)
    (i j : Fin 4) :
    ricci g x i j = ((E x)ᵀ * (Matrix.of fun d b => ∑ a, (DA a b - DA b a + Ah a x * Ah b x - Ah b x * Ah a x
      - ∑ e, cc e a b • Ah e x) a d) * E x) i j := by
  have hE0 := hE1.self_of_nhds
  have hAd : ∀ i, DM (fun y => ∑ b, E y b i • Ah b y) x := by
    intro i a b
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact DifferentiableAt.fun_sum fun k _ => (hE0 k i).mul (hA k a b)
  have hdA : ∀ i j, dM i (fun y => ∑ b, E y b j • Ah b y) x
      = ∑ b, (dM i E x b j • Ah b x + E x b j • ∑ c, E x c i • DA c b) := by
    intro i j
    ext a b
    have h1 : dM i (fun y => ∑ b, E y b j • Ah b y) x a b
        = sp i (fun y => ∑ c, E y c j * Ah c y a b) x :=
      sp_congr (Filter.Eventually.of_forall fun y => by
        simp [Matrix.sum_apply, Matrix.smul_apply])
    rw [h1, sp_sum (f := fun c y => E y c j * Ah c y a b) fun k _ => (hE0 k j).fun_mul (hA k a b),
      Matrix.sum_apply]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [sp_mul (hE0 c j) (hA c a b), ← hDA i c]
    rfl
  rw [ricci_frame (A := fun i y => ∑ b, E y b i • Ah b y) hg hGs hGd hi hE1 hG1 hEi hAd hE2 hdd
    ?_ htor i j]
  · have hie : Ei x * E x = 1 := hi.self_of_nhds
    have hF : ∀ k, (dM k (fun y => ∑ b, E y b j • Ah b y) x - dM j (fun y => ∑ b, E y b k • Ah b y) x
        + (∑ b, E x b k • Ah b x) * (∑ b, E x b j • Ah b x)
        - (∑ b, E x b j • Ah b x) * (∑ b, E x b k • Ah b x))
        = ∑ a, ∑ b, (E x a k * E x b j) • (DA a b - DA b a + Ah a x * Ah b x - Ah b x * Ah a x
          - ∑ e, cc e a b • Ah e x) := by
      intro k
      ext p q
      rw [hdA, hdA]
      have hcc' : ∀ e, dM k E x e j = dM j E x e k - ∑ b, ∑ c, E x b k * E x c j * cc e b c :=
        fun e => by have := hcc k j e; linarith
      simp only [hcc', Fin.sum_univ_four, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
        Matrix.mul_apply, smul_eq_mul]
      ring
    simp only [hF]
    have hEE : E x * Ei x = 1 := mul_eq_one_comm.mp hie
    generalize hR : (fun a b => DA a b - DA b a + Ah a x * Ah b x - Ah b x * Ah a x
      - ∑ e, cc e a b • Ah e x) = R
    have hR' : ∀ a b, DA a b - DA b a + Ah a x * Ah b x - Ah b x * Ah a x
      - ∑ e, cc e a b • Ah e x = R a b := fun a b => congrFun (congrFun hR a) b
    simp only [hR']
    have h3 : ∀ a b, ∑ k, E x a k * (Ei x * (R a b * E x)) k i = (R a b * E x) a i := by
      intro a b
      rw [← Matrix.mul_apply, ← Matrix.mul_assoc, hEE, Matrix.one_mul]
    calc ∑ k, (Ei x * (∑ a, ∑ b, (E x a k * E x b j) • R a b) * E x) k i
        = ∑ k, ∑ a, ∑ b, E x b j * (E x a k * (Ei x * (R a b * E x)) k i) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          simp only [Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
            Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_assoc]
          exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      _ = ∑ a, ∑ b, E x b j * ∑ k, E x a k * (Ei x * (R a b * E x)) k i := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun b _ => by rw [Finset.mul_sum]
      _ = _ := by
          simp only [h3]
          clear h3 hF hR hR'
          simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Finset.mul_sum,
            Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun a _ => by ring
  · filter_upwards [hcompat] with y hy i
    rw [hy i]
    simp only [Matrix.transpose_sum, Matrix.transpose_smul, Finset.sum_mul, Finset.mul_sum,
      Matrix.smul_mul, Matrix.mul_smul, smul_add, Finset.sum_add_distrib]

end KerrPerfectFluid
