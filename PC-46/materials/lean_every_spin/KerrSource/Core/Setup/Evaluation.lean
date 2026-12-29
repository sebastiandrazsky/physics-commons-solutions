import KerrSource.Core.Setup.Path

/-! # Evaluation of formal fields on the path of a state, on `S` and in the core, and the norms -/

open Polynomial Set
open scoped ENNReal NNReal

namespace KerrPerfectFluid

variable [Spin]

namespace ExA

set_option linter.unusedVariables false

noncomputable section

namespace Tr

variable {D : Type} [NormedCommRing D] [NormedAlgebra ℝ D]

/-- A constant; a series in `μ`; `ϖ κ₁`, `ϖ κ₂`, `ν μ`. -/
def cst (N : ℕ) (d : D) : Tr N D := sgl (0, 0, 0) d
def ser (N : ℕ) (c : ℕ → D) : Tr N D := ⟨fun q => if q.1 = 0 ∧ q.2.1 = 0 ∧ q.2.2 < N then c q.2.2 else 0, fun q h => by
  rw [if_neg]; rintro ⟨h1, h2, h3⟩; exact h ⟨by rw [h1, h2]; norm_num, h3⟩⟩
def k1 (N : ℕ) (ϖ : ℝ) : Tr N D := sgl (1, 0, 0) (algebraMap ℝ D ϖ)
def k2 (N : ℕ) (ϖ : ℝ) : Tr N D := sgl (0, 1, 0) (algebraMap ℝ D ϖ)
def km (N : ℕ) (ν : ℝ) : Tr N D := sgl (0, 0, 1) (algebraMap ℝ D ν)
theorem km_pow (N : ℕ) (ν : ℝ) : (km N ν : Tr N D) ^ N = 0 := by
  have h : ∀ k : ℕ, (km N ν : Tr N D) ^ k = sgl (0, 0, k) (algebraMap ℝ D ν ^ k) := fun k => by
    induction k with
    | zero => rw [pow_zero, pow_zero]; rfl
    | succ k ih => rw [pow_succ, ih, km, sgl_mul, ← pow_succ]; rfl
  rw [h]
  refine ext' fun q hq => ?_
  show (if q = (0, 0, N) ∧ live N q then _ else (0:D)) = 0
  refine if_neg ?_
  rintro ⟨rfl, h2⟩
  exact lt_irrefl _ h2.2

/-- Points of the path: `x : D` is the parameter, `sg = ς`, `sgi = ς⁻¹`. -/
def rP (N : ℕ) (ϖ : ℝ) (x : D) (l : ℕ → D) : Tr N D := cst N x + cst N (x * (1 - x)) * (ser N l + k1 N ϖ)
def zP (N : ℕ) (ϖ : ℝ) (sgi : D) (gi : ℕ → D) : Tr N D := cst N sgi * (1 - k2 N ϖ + k2 N ϖ ^ 2) * (1 + ser N gi)
def nP (N : ℕ) (ϖ : ℝ) (x sg : D) (l g : ℕ → D) : Tr N D := rP N ϖ x l * cst N sg * (1 + k2 N ϖ) * (1 + ser N g)

end Tr

/-! ### Auxiliary: homomorphisms of the coefficients -/

namespace Ctx

section

variable {B B' : Type} [NormedCommRing B] [NormedAlgebra ℝ B] [CompleteSpace B] [NormedCommRing B'] [NormedAlgebra ℝ B'] [CompleteSpace B']

theorem evF_map (Ψ : B →ₐ[ℝ] B') (hc : Continuous Ψ) (z n : B) (F : Fld) : Ψ (evF z n F) = evF (Ψ z) (Ψ n) F := by
  show Ψ (∑' q : ℕ × ℕ, cf F.1 q.1 q.2 • (z ^ q.1 * n ^ q.2)) = ∑' q : ℕ × ℕ, cf F.1 q.1 q.2 • (Ψ z ^ q.1 * Ψ n ^ q.2)
  rw [((evR_laws z n).2.2.2 F.1 F.2).of_norm.map_tsum Ψ hc]
  exact tsum_congr fun q => by rw [map_smul, map_mul, map_pow, map_pow]
theorem evN_map (Ψ : B →ₐ[ℝ] B') (hc : Continuous Ψ) (z n : B) (N : ℕ) (m : B) (hm : m ^ N = 0) (hm' : (Ψ m) ^ N = 0) (F : Mu Fld) :
    Ψ (evN (evF z n) N m hm F) = evN (evF (Ψ z) (Ψ n)) N (Ψ m) hm' F := by
  rw [evN_apply, evN_apply, map_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [map_mul, map_pow, evF_map Ψ hc]

end

section

variable {D D' : Type} [NormedCommRing D] [NormedAlgebra ℝ D] [CompleteSpace D] [NormedCommRing D'] [NormedAlgebra ℝ D'] [CompleteSpace D']

/-- Evaluation of a formal field at the path with the given data. -/
def pe (N : ℕ) (ϖ ν : ℝ) (x sg sgi : D) (l g gi : ℕ → D) : Mu Fld →ₐ[ℝ] Tr N D :=
  evN (evF (Tr.zP N ϖ sgi gi) (Tr.nP N ϖ x sg l g)) N (Tr.km N ν) (Tr.km_pow _ _)
theorem pe_map (φ : D →ₐ[ℝ] D') (K : ℝ) (hK : ∀ a, ‖φ a‖ ≤ K * ‖a‖) (N : ℕ) (ϖ ν : ℝ) (x sg sgi : D) (l g gi : ℕ → D) (F : Mu Fld) (q : Ix) :
    φ ((pe N ϖ ν x sg sgi l g gi F).co q) =
      (pe N ϖ ν (φ x) (φ sg) (φ sgi) (fun k => φ (l k)) (fun k => φ (g k)) (fun k => φ (gi k)) F).co q := by
  obtain ⟨Ψ, h1, h2⟩ := Tr.map_laws (N := N) φ K hK
  have hc : Continuous Ψ := AddMonoidHomClass.continuous_of_bound Ψ K h2
  have hs : ∀ i c, Ψ (Tr.sgl i c) = Tr.sgl i (φ c) := fun i c => Tr.ext' fun q _ => by
    rw [h1]; show φ (if _ then c else 0) = if _ then φ c else 0
    split_ifs
    · rfl
    · exact map_zero φ
  have hk1 : Ψ (Tr.k1 N ϖ) = Tr.k1 N ϖ := by unfold Tr.k1; rw [hs, AlgHom.commutes]
  have hk2 : Ψ (Tr.k2 N ϖ) = Tr.k2 N ϖ := by unfold Tr.k2; rw [hs, AlgHom.commutes]
  have hkm : Ψ (Tr.km N ν) = Tr.km N ν := by unfold Tr.km; rw [hs, AlgHom.commutes]
  have hcs : ∀ d, Ψ (Tr.cst N d) = Tr.cst N (φ d) := fun d => hs _ _
  have hse : ∀ c : ℕ → D, Ψ (Tr.ser N c) = Tr.ser N fun k => φ (c k) := fun c => Tr.ext' fun q _ => by
    rw [h1]; show φ (if _ then _ else 0) = if _ then _ else 0
    split_ifs
    · rfl
    · exact map_zero φ
  have hz : Ψ (Tr.zP N ϖ sgi gi) = Tr.zP N ϖ (φ sgi) fun k => φ (gi k) := by
    unfold Tr.zP; simp only [map_mul, map_add, map_sub, map_one, map_pow, hcs, hse, hk2]
  have hn : Ψ (Tr.nP N ϖ x sg l g) = Tr.nP N ϖ (φ x) (φ sg) (fun k => φ (l k)) fun k => φ (g k) := by
    unfold Tr.nP Tr.rP; simp only [map_mul, map_add, map_sub, map_one, hcs, hse, hk2, hk1]
  rw [← h1]
  congr 1
  unfold pe
  rw [evN_map Ψ hc _ _ N _ _ (by rw [hkm]; exact Tr.km_pow _ _)]
  simp only [hz, hn, hkm]

end

end Ctx

variable {fx : Fx}

/-- The formal path `(ℓ, g)`, with `(1 + g)(1 + gi) = 1`. -/
structure Pth (p : Rd fx) where
  (l g gi : ℕ → p.LP)
  inv : ∀ n, g n + gi n + ∑ q ∈ Finset.HasAntidiagonal.antidiagonal n, g q.1 * gi q.2 = 0
  /-- only even powers of `ς`: then symmetric fields have only even modes along the path -/
  ev : ∀ n j, Odd j → (l n).co j = 0 ∧ (g n).co j = 0 ∧ (gi n).co j = 0

namespace Par

variable (p : Par fx)

/-- Coefficients of the path as constant functions, and with a smaller weight. -/
theorem toPA_le (a : ℕ) (ha : a ≤ 3) (j : ℤ) (c : ℝ) :
    (Wpa p.Ro p.ri p.ri_pos p.ri_le a ha).n j (Algebra.ofId ℝ CI c) ≤ 3 * (Wpt p.Ro p.ri p.ri_pos p.ri_le 5).n j c := by
  show om p.Ro p.ri j * (2 * ‖algebraMap ℝ CI c‖ + pw a j * intA (algebraMap ℝ CI c)) ≤ 3 * (om p.Ro p.ri j * pw 5 j * |c|)
  have h1 := (om_laws p.ri_pos p.ri_le).1 j
  have h2 := (pw_laws a).1 j
  have h3 : ‖algebraMap ℝ CI c‖ = |c| := by rw [norm_algebraMap', Real.norm_eq_abs]
  have h4 := intA_laws.1 (algebraMap ℝ CI c)
  have h5 : pw a j ≤ pw 5 j := pow_le_pow_right₀ (by rw [Real.one_le_sqrt]; linarith [abs_nonneg (j:ℝ)]) (by omega)
  rw [h3] at h4 ⊢
  have h6 : 2 * |c| + pw a j * intA (algebraMap ℝ CI c) ≤ 3 * (pw 5 j * |c|) := by
    have h7 : pw a j * intA (algebraMap ℝ CI c) ≤ pw 5 j * |c| := mul_le_mul h5 h4.2 h4.1 (by linarith)
    have h8 : 1 * |c| ≤ pw 5 j * |c| := mul_le_mul_of_nonneg_right (h2.trans h5) (abs_nonneg c)
    linarith
  calc _ ≤ om p.Ro p.ri j * (3 * (pw 5 j * |c|)) := mul_le_mul_of_nonneg_left h6 h1.le
    _ = _ := by ring
theorem toPT_le (a : ℕ) (ha : a ≤ 5) (j : ℤ) (c : ℝ) :
    (Wpt p.Ro p.ri p.ri_pos p.ri_le a).n j (AlgHom.id ℝ ℝ c) ≤ 1 * (Wpt p.Ro p.ri p.ri_pos p.ri_le 5).n j c := by
  show om p.Ro p.ri j * pw a j * |c| ≤ 1 * (om p.Ro p.ri j * pw 5 j * |c|)
  have h1 := (om_laws p.ri_pos p.ri_le).1 j
  have h5 : pw a j ≤ pw 5 j := pow_le_pow_right₀ (by rw [Real.one_le_sqrt]; linarith [abs_nonneg (j:ℝ)]) ha
  rw [one_mul]; gcongr
def toPA (a : ℕ) (ha : a ≤ 3) : p.LP →ₐ[ℝ] LA (Wpa p.Ro p.ri p.ri_pos p.ri_le a ha) := LA.map (Algebra.ofId ℝ CI) 3 (p.toPA_le a ha)
def toPT (a : ℕ) (ha : a ≤ 5) : p.LP →ₐ[ℝ] LA (Wpt p.Ro p.ri p.ri_pos p.ri_le a) := LA.map (AlgHom.id ℝ ℝ) 1 (p.toPT_le a ha)
/-- The function `x`. -/
def xf : CI := ⟨Subtype.val, continuous_subtype_val⟩

/-- **Restriction of a formal field to the path.** -/
def ph (u : Pth p.toRd) (a : ℕ) (ha : a ≤ 3) : Mu Fld →ₐ[ℝ] p.PA a ha :=
  evN (evF (Tr.zP p.N p.ϖ (LA.sgl (-1) 1) fun k => p.ν ^ k • p.toPA a ha (u.gi k))
    (Tr.nP p.N p.ϖ (LA.sgl 0 xf) (LA.sgl 1 1) (fun k => p.ν ^ k • p.toPA a ha (u.l k)) fun k => p.ν ^ k • p.toPA a ha (u.g k)))
    p.N (Tr.km p.N p.ν) (Tr.km_pow _ _)
/-- Its value at one parameter `x₀`; the values on `S` belong to `x₀ = 1`. -/
def at_ (u : Pth p.toRd) (a : ℕ) (ha : a ≤ 5) (x₀ : ℝ) : Mu Fld →ₐ[ℝ] p.PT a :=
  evN (evF (Tr.zP p.N p.ϖ (LA.sgl (-1) 1) fun k => p.ν ^ k • p.toPT a ha (u.gi k))
    (Tr.nP p.N p.ϖ (algebraMap ℝ _ x₀) (LA.sgl 1 1) (fun k => p.ν ^ k • p.toPT a ha (u.l k)) fun k => p.ν ^ k • p.toPT a ha (u.g k)))
    p.N (Tr.km p.N p.ν) (Tr.km_pow _ _)
abbrev bd (u : Pth p.toRd) (a : ℕ) (ha : a ≤ 5) : Mu Fld →ₐ[ℝ] p.PT a := p.at_ u a ha 1
/-- The field itself, in the algebra of the core. -/
def co : Mu Fld →ₐ[ℝ] p.CO :=
  evN (evF (Tr.cst p.N (LA.sgl (1, 0) 1)) (Tr.cst p.N (LA.sgl (0, 1) 1))) p.N (Tr.km p.N p.ν) (Tr.km_pow _ _)

/-! ## Norms -/

/-- Coefficients of `κ^. μ^k ς^j` as functions of `x`. -/
abbrev Cf := Ix → ℤ → CI
def raw {a : ℕ} {ha : a ≤ 3} (f : p.PA a ha) : Cf := fun q j => (f.co q).co j
/-- `Σ ω_j (1+|j|)^{a/2} sup_x |f_j|` and the same with `∫₀¹`. -/
def sN (a : ℕ) (c : Cf) : ℝ≥0∞ := ∑' (q : Ix) (j : ℤ), ENNReal.ofReal (om p.Ro p.ri j * pw a j * ‖c q j‖)
def iN (a : ℕ) (c : Cf) : ℝ≥0∞ := ∑' (q : Ix) (j : ℤ), ENNReal.ofReal (om p.Ro p.ri j * pw a j * intA (c q j))
/-- The coefficients of a field along the path. They do not depend on the weight. -/
def h (u : Pth p.toRd) (F : Mu Fld) : Cf := p.raw (p.ph u 3 le_rfl F)
/-- `F`, `V_F`, `V̄_F` in the core. -/
def K (F : Mu Fld) : ℝ≥0∞ := ‖p.co F‖ₑ + ‖p.co (mc V F)‖ₑ + ‖p.co (mc Vb F)‖ₑ

theorem Ctx.toPA_co (a : ℕ) (ha : a ≤ 3) (f : p.LP) (j : ℤ) : (p.toPA a ha f).co j = algebraMap ℝ CI (f.co j) :=
  (LA.map_laws (Algebra.ofId ℝ CI) 3 (p.toPA_le a ha)).choose_spec.1 f j
theorem Ctx.toPT_co (a : ℕ) (ha : a ≤ 5) (f : p.LP) (j : ℤ) : (p.toPT a ha f).co j = f.co j :=
  (LA.map_laws (AlgHom.id ℝ ℝ) 1 (p.toPT_le a ha)).choose_spec.1 f j
theorem Ctx.algebraMap_co {G E : Type} [AddCommGroup G] [NormedCommRing E] [NormedAlgebra ℝ E] [CompleteSpace E] {W : Wgt G E}
    (c : ℝ) : algebraMap ℝ (LA W) c = LA.sgl 0 (algebraMap ℝ E c) := by
  classical
  refine LA.ext' fun j => ?_
  rw [Algebra.algebraMap_eq_smul_one, LA.co_smul]
  show c • (if j = 0 then (1:E) else 0) = if j = 0 then algebraMap ℝ E c else 0
  split_ifs
  · rw [Algebra.algebraMap_eq_smul_one]
  · exact smul_zero c
theorem Ctx.at_eq (u : Pth p.toRd) (a : ℕ) (ha : a ≤ 5) (x : ℝ) (F : Mu Fld) (q : Ix) (j : ℤ) :
    ((p.at_ u a ha x F).co q).co j = ((p.at_ u 0 (by norm_num) x F).co q).co j := by
  have hle : ∀ j (c : ℝ), (Wpt p.Ro p.ri p.ri_pos p.ri_le 0).n j (AlgHom.id ℝ ℝ c) ≤ 1 * (Wpt p.Ro p.ri p.ri_pos p.ri_le a).n j c := fun j c => by
    show om p.Ro p.ri j * pw 0 j * |c| ≤ 1 * (om p.Ro p.ri j * pw a j * |c|)
    have h1 := (om_laws p.ri_pos p.ri_le).1 j
    have h5 : pw 0 j ≤ pw a j := pow_le_pow_right₀ (by rw [Real.one_le_sqrt]; linarith [abs_nonneg (j:ℝ)]) a.zero_le
    rw [one_mul]; gcongr
  obtain ⟨φ, h1, h2⟩ := LA.map_laws (AlgHom.id ℝ ℝ) 1 hle
  have h := Ctx.pe_map φ 1 h2 p.N p.ϖ p.ν (algebraMap ℝ _ x) (LA.sgl 1 1) (LA.sgl (-1) 1) (fun k => p.ν ^ k • p.toPT a ha (u.l k))
    (fun k => p.ν ^ k • p.toPT a ha (u.g k)) (fun k => p.ν ^ k • p.toPT a ha (u.gi k)) F q
  have e : ((p.at_ u a ha x F).co q).co j = (φ ((p.at_ u a ha x F).co q)).co j := (h1 _ _).symm
  rw [e]
  refine (congrArg (fun f => LA.co f j) h).trans ?_
  have hs : ∀ i, φ (LA.sgl i 1) = LA.sgl i 1 := fun i => LA.ext' fun j => h1 _ _
  have hp : ∀ (f : p.LP) (k : ℕ), φ (p.ν ^ k • p.toPT a ha f) = p.ν ^ k • p.toPT 0 (by norm_num) f := fun f k => LA.ext' fun j => by
    rw [h1, LA.co_smul, LA.co_smul, Ctx.toPT_co, Ctx.toPT_co]; rfl
  simp only [hs, hp, AlgHom.commutes]
  rfl
/-- Evaluation at one point of the path. -/
theorem Ctx.ph_at (u : Pth p.toRd) (a : ℕ) (ha : a ≤ 3) (x : I01) (F : Mu Fld) (q : Ix) (j : ℤ) :
    ((p.ph u a ha F).co q).co j x = ((p.at_ u 0 (by norm_num) x F).co q).co j := by
  let ε : CI →ₐ[ℝ] ℝ := ContinuousMap.evalAlgHom ℝ ℝ x
  have hle : ∀ j (c : CI), (Wpt p.Ro p.ri p.ri_pos p.ri_le 0).n j (ε c) ≤ 1 * (Wpa p.Ro p.ri p.ri_pos p.ri_le a ha).n j c := fun j c => by
    show om p.Ro p.ri j * pw 0 j * |c x| ≤ 1 * (om p.Ro p.ri j * (2 * ‖c‖ + pw a j * intA c))
    have h1 := (om_laws p.ri_pos p.ri_le).1 j
    have h2 : |c x| ≤ ‖c‖ := c.norm_coe_le_norm x
    have h3 : 0 ≤ pw a j * intA c := mul_nonneg (zero_le_one.trans ((pw_laws a).1 j)) (intA_laws.1 c).1
    rw [one_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ h1.le
    rw [show pw 0 j = 1 from pow_zero _]
    linarith [norm_nonneg c]
  obtain ⟨φ, h1, h2⟩ := LA.map_laws ε 1 hle
  have h := Ctx.pe_map φ 1 h2 p.N p.ϖ p.ν (LA.sgl 0 xf) (LA.sgl 1 1) (LA.sgl (-1) 1) (fun k => p.ν ^ k • p.toPA a ha (u.l k))
    (fun k => p.ν ^ k • p.toPA a ha (u.g k)) (fun k => p.ν ^ k • p.toPA a ha (u.gi k)) F q
  have e : ((p.ph u a ha F).co q).co j x = (φ ((p.ph u a ha F).co q)).co j := (h1 _ _).symm
  rw [e]
  refine (congrArg (fun f => LA.co f j) h).trans ?_
  have hs : ∀ i c, φ (LA.sgl i c) = LA.sgl i (ε c) := fun i c => LA.ext' fun j => by
    rw [h1]; unfold LA.sgl; dsimp only
    split_ifs
    · rfl
    · exact map_zero ε
  have hp : ∀ (f : p.LP) (k : ℕ), φ (p.ν ^ k • p.toPA a ha f) = p.ν ^ k • p.toPT 0 (by norm_num) f := fun f k => LA.ext' fun j => by
    rw [h1, LA.co_smul, LA.co_smul, Ctx.toPA_co, Ctx.toPT_co, map_smul, AlgHom.commutes]; rfl
  have hx : φ (LA.sgl 0 xf) = algebraMap ℝ _ (x : ℝ) := by rw [hs, Ctx.algebraMap_co]; rfl
  simp only [hx, hs, hp, map_one]
  rfl
theorem raw_ph (u : Pth p.toRd) (a : ℕ) (ha : a ≤ 3) (F : Mu Fld) : p.raw (p.ph u a ha F) = p.h u F ∧
    ‖p.ph u a ha F‖ₑ = 2 * p.sN 0 (p.h u F) + p.iN a (p.h u F) := by
  have h0 : p.raw (p.ph u a ha F) = p.h u F := by
    funext q j; ext x
    exact (Ctx.ph_at p u a ha x F q j).trans (Ctx.ph_at p u 3 le_rfl x F q j).symm
  refine ⟨h0, ?_⟩
  rw [← h0]
  generalize p.ph u a ha F = f
  have e1 : ∀ q, ‖f.co q‖ₑ = ∑' j : ℤ, (2 * ENNReal.ofReal (om p.Ro p.ri j * pw 0 j * ‖(f.co q).co j‖) +
      ENNReal.ofReal (om p.Ro p.ri j * pw a j * intA ((f.co q).co j))) := fun q => by
    rw [← ofReal_norm_eq_enorm, LA.norm_def, ENNReal.ofReal_tsum_of_nonneg (fun j => (Wpa _ _ _ _ a ha).nonneg j _) (f.co q).sm]
    refine tsum_congr fun j => ?_
    have h1 := ((om_laws p.ri_pos p.ri_le).1 j).le
    have h2 := zero_le_one.trans ((pw_laws a).1 j)
    have h3 := (intA_laws.1 ((f.co q).co j)).1
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add
      (by rw [show pw 0 j = 1 from pow_zero _]; positivity) (by positivity)]
    congr 1
    show om p.Ro p.ri j * (2 * ‖(f.co q).co j‖ + pw a j * intA ((f.co q).co j)) = _
    rw [show pw 0 j = 1 from pow_zero _]; ring
  have e2 : ‖f‖ₑ = ∑ q ∈ liveS p.N, ‖f.co q‖ₑ := by
    rw [← ofReal_norm_eq_enorm, show ‖f‖ = ∑ q ∈ liveS p.N, ‖f.co q‖ from rfl, ENNReal.ofReal_sum_of_nonneg fun q _ => norm_nonneg _]
    exact Finset.sum_congr rfl fun q _ => ofReal_norm_eq_enorm _
  have e3 : ‖f‖ₑ = ∑' q, ‖f.co q‖ₑ := by
    rw [e2, tsum_eq_sum (s := liveS p.N)]
    intro q hq
    have hl : ¬ live p.N q := fun hl => hq (by
      obtain ⟨h1, h2⟩ := hl
      simp only [liveS, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      exact ⟨⟨by omega, by omega, h2⟩, h1, h2⟩)
    rw [f.van q hl, enorm_zero]
  rw [e3, sN, iN, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
  refine tsum_congr fun q => ?_
  rw [e1, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]; rfl
/-- Values at a point of the path are values of the coefficients. -/
theorem at_ph (u : Pth p.toRd) (a : ℕ) (ha : a ≤ 5) (F : Mu Fld) (x : I01) (q : Ix) (j : ℤ) :
    ((p.at_ u a ha x F).co q).co j = p.h u F q j x :=
  (Ctx.at_eq p u a ha x F q j).trans (Ctx.ph_at p u 3 le_rfl x F q j).symm
/-- `Σ_n (Λ Ro²)^n (1+n)^{a/2} (1+nϖ)² |e_n|` for a law `E = Σ e_n x^n`. -/
def lN (a : ℕ) (E : Mu ℝ[X]) : ℝ≥0∞ := ∑' (n : ℕ), ENNReal.ofReal ((fx.Λ * p.Ro ^ 2) ^ n * pw a n * (1 + n * p.ϖ) ^ 2 *
  ∑ k ∈ Finset.range p.N, p.ν ^ k * |(PowerSeries.coeff k E).coeff n|)

/-- Size of the path, and the smallness of `1/Ro`, `ϖ` and the path. -/
def pN (u : Pth p.toRd) : ℝ≥0∞ := ∑ k ∈ Finset.range p.N, ENNReal.ofReal (p.ν ^ k) * (‖u.l k‖ₑ + ‖u.g k‖ₑ + ‖u.gi k‖ₑ)
structure Sm (δ : ℝ≥0) (u : Pth p.toRd) : Prop where
  R : p.Ro⁻¹ ≤ δ
  ϖ : p.ϖ ≤ δ
  path : p.pN u ≤ δ

/-- **The path is adapted to `χ`**: at `x = ρ_*`, `κ = 0`, `s = -Λ ς²` and `∂_η s = 0`. -/
def Adp (u : Pth p.toRd) (w : St) : Prop :=
  let P : Ix → Prop := fun q => q.1 = 0 ∧ q.2.1 = 0
  (∀ q, P q → ∀ j, ((p.at_ u 3 (by norm_num) fx.ρs w.s).co q).co j = if q.2.2 = 0 ∧ j = 2 then -fx.Λ else 0) ∧
  ∀ q, P q → ∀ j, ((p.at_ u 3 (by norm_num) fx.ρs (mc Dn w.s)).co q).co j = 0

end Par

end

end ExA

end KerrPerfectFluid
