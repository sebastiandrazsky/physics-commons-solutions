import Ring.Chk
import Ring.PolysA
/-! The polynomials at `q = c = b = 0`. -/
set_option Elab.async false
namespace Ring5
noncomputable def hd1 {α : Type} (l : List α) : List α := List.rec [] (fun a _ _ => [a]) l
noncomputable def mp {α β : Type} (f : α → β) (l : List α) : List β := List.rec [] (fun a _ ih => f a :: ih) l
/-- Keeps the terms without `q`, `c`, `b`. -/
noncomputable def Data.tr (d : Data) : Data := mp (mp fun l => mp (fun l => mp hd1 (hd1 l)) (hd1 l)) d
section
variable {α β : Type} {R : Type*} [CommRing R]
theorem hor_hd1 (f : α → R) (l : List α) : hor f 0 (hd1 l) = hor f 0 l := by
  cases l with
  | nil => rfl
  | cons a l => show f a + 0 * 0 = f a + 0 * _; ring
theorem hor_mp (g : α → β) (f : β → R) (f' : α → R) (h : ∀ a, f (g a) = f' a) (x : R) (l : List α) : hor f x (mp g l) = hor f' x l := by
  induction l with
  | nil => rfl
  | cons a l ih => show f (g a) + x * hor f x (mp g l) = f' a + x * hor f' x l; rw [ih, h]
end
theorem Data.tr_ev {R : Type*} [CommRing R] (d : Data) (x : Fin 7 → R) (h4 : x 4 = 0) (h5 : x 5 = 0) (h6 : x 6 = 0) : d.tr.ev 0 0 x = d.ev 0 0 x := by
  unfold Data.ev Data.tr
  rw [h4, h5, h6]
  refine hor_mp _ _ _ (fun l => ?_) _ _
  refine hor_mp _ _ _ (fun l => ?_) _ _
  rw [hor_mp _ _ _ (fun l => ?_) _ _, hor_hd1]
  rw [hor_mp _ _ _ (fun l => hor_hd1 _ l) _ _, hor_hd1]
kcheck X0_ok : XD.tr.ok ![2, 2, 6, 5, 0, 0, 0] 108800
kcheck X0_par : XD.tr.par false
kcheck Gss0_ok : GssD.tr.ok ![4, 4, 8, 7, 0, 0, 0] 6677048
kcheck Gss0_par : GssD.tr.par false
kcheck as0_ok : asD.tr.ok ![2, 2, 7, 6, 0, 0, 0] 242558
kcheck as0_par : asD.tr.par false
noncomputable def X0A : At := ⟨XD.tr, ![2, 2, 6, 5, 0, 0, 0], 108800, X0_ok, false, X0_par⟩
noncomputable def Gss0A : At := ⟨GssD.tr, ![4, 4, 8, 7, 0, 0, 0], 6677048, Gss0_ok, false, Gss0_par⟩
noncomputable def as0A : At := ⟨asD.tr, ![2, 2, 7, 6, 0, 0, 0], 242558, as0_ok, false, as0_par⟩
/-- `Gss X - s² as² + g(u) X²` at `q = c = b = 0` -/
noncomputable def id_base : E := .add (.sub (.mul (.at Gss0A 0 0) (.at X0A 0 0)) (.mul (.mul (.sub (.var 0) (.var 1)) (.sub (.var 0) (.var 1))) (.mul (.at as0A 0 0) (.at as0A 0 0))))
  (.mul (.mul (.add (.add (.mul (.var 0) (.var 0)) (.mul (.sub (.var 2) (.con 2)) (.var 0))) (.con 1))
    (.add (.sub (.mul (.mul (.var 3) (.var 3)) (.mul (.var 0) (.var 0))) (.mul (.sub (.add (.con 1) (.mul (.var 3) (.var 3))) (.mul (.mul (.var 3) (.var 3)) (.var 2))) (.var 0))) (.con 1)))
   (.mul (.at X0A 0 0) (.at X0A 0 0)))
kcheck sz_base : id_base.sz 8 16 1
kcheck pc_base : id_base.pc
kcheck ck_base_00 : id_base.zl 8 16 (0, false) (0, false) (bls 1)
kcheck ck_base_01 : id_base.zl 8 16 (0, false) (1, false) (bls 1)
kcheck ck_base_02 : id_base.zl 8 16 (0, false) (1, true) (bls 1)
kcheck ck_base_03 : id_base.zl 8 16 (0, false) (2, false) (bls 1)
kcheck ck_base_04 : id_base.zl 8 16 (0, false) (2, true) (bls 1)
theorem row_base_0 : id_base.Row 8 16 1 0 := ⟨ck_base_00, ck_base_01, ck_base_02, ck_base_03, ck_base_04⟩
kcheck ck_base_10 : id_base.zl 8 16 (1, false) (0, false) (bls 1)
kcheck ck_base_11 : id_base.zl 8 16 (1, false) (1, false) (bls 1)
kcheck ck_base_12 : id_base.zl 8 16 (1, false) (1, true) (bls 1)
kcheck ck_base_13 : id_base.zl 8 16 (1, false) (2, false) (bls 1)
kcheck ck_base_14 : id_base.zl 8 16 (1, false) (2, true) (bls 1)
theorem row_base_1 : id_base.Row 8 16 1 1 := ⟨ck_base_10, ck_base_11, ck_base_12, ck_base_13, ck_base_14⟩
kcheck ck_base_20 : id_base.zl 8 16 (2, false) (0, false) (bls 1)
kcheck ck_base_21 : id_base.zl 8 16 (2, false) (1, false) (bls 1)
kcheck ck_base_22 : id_base.zl 8 16 (2, false) (1, true) (bls 1)
kcheck ck_base_23 : id_base.zl 8 16 (2, false) (2, false) (bls 1)
kcheck ck_base_24 : id_base.zl 8 16 (2, false) (2, true) (bls 1)
theorem row_base_2 : id_base.Row 8 16 1 2 := ⟨ck_base_20, ck_base_21, ck_base_22, ck_base_23, ck_base_24⟩
kcheck ck_base_30 : id_base.zl 8 16 (3, false) (0, false) (bls 1)
kcheck ck_base_31 : id_base.zl 8 16 (3, false) (1, false) (bls 1)
kcheck ck_base_32 : id_base.zl 8 16 (3, false) (1, true) (bls 1)
kcheck ck_base_33 : id_base.zl 8 16 (3, false) (2, false) (bls 1)
kcheck ck_base_34 : id_base.zl 8 16 (3, false) (2, true) (bls 1)
theorem row_base_3 : id_base.Row 8 16 1 3 := ⟨ck_base_30, ck_base_31, ck_base_32, ck_base_33, ck_base_34⟩
kcheck ck_base_40 : id_base.zl 8 16 (4, false) (0, false) (bls 1)
kcheck ck_base_41 : id_base.zl 8 16 (4, false) (1, false) (bls 1)
kcheck ck_base_42 : id_base.zl 8 16 (4, false) (1, true) (bls 1)
kcheck ck_base_43 : id_base.zl 8 16 (4, false) (2, false) (bls 1)
kcheck ck_base_44 : id_base.zl 8 16 (4, false) (2, true) (bls 1)
theorem row_base_4 : id_base.Row 8 16 1 4 := ⟨ck_base_40, ck_base_41, ck_base_42, ck_base_43, ck_base_44⟩
theorem z_base {R : Type*} [CommRing R] (x : Fin 7 → R) : id_base.ev x = 0 :=
  E.done (by norm_num) sz_base pc_base row_base_0 row_base_1 row_base_2 row_base_3 row_base_4 x
/-- At `q = c = b = 0`: `Gss X - s² as² = -g(u) X²`. -/
theorem base (y : Fin 7 → ℝ) (h4 : y 4 = 0) (h5 : y 5 = 0) (h6 : y 6 = 0) :
    GssA.d.ev 0 0 y * XA.d.ev 0 0 y - (y 0 - y 1) ^ 2 * asA.d.ev 0 0 y ^ 2 =
      -((y 0 ^ 2 + (y 2 - 2) * y 0 + 1) * (y 3 ^ 2 * y 0 ^ 2 - (1 + y 3 ^ 2 - y 3 ^ 2 * y 2) * y 0 + 1)) * XA.d.ev 0 0 y ^ 2 := by
  have h := z_base y
  simp only [id_base, E.ev, Int.cast_ofNat, Int.cast_one] at h
  have e1 : Gss0A.d.ev 0 0 y = GssA.d.ev 0 0 y := GssD.tr_ev y h4 h5 h6
  have e2 : X0A.d.ev 0 0 y = XA.d.ev 0 0 y := XD.tr_ev y h4 h5 h6
  have e3 : as0A.d.ev 0 0 y = asA.d.ev 0 0 y := asD.tr_ev y h4 h5 h6
  rw [e1, e2, e3] at h
  linear_combination h
end Ring5
