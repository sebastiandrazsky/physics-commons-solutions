import Ring.Chk
import Ring.PolysA
import Ring.PolysB
set_option Elab.async false
namespace Ring5
/-- identity `inv22` -/
noncomputable def id_inv22 : E := (.sub (.add (.add (.mul (.mul (.sub (.var 0) (.var 1)) (.sub (.var 0) (.var 1))) (.sub (.mul (.at GtsA 0 0) (.at NtsA 0 0)) (.mul (.at asA 0 0) (.at rsA 0 0)))) (.mul (.at GpsA 0 0) (.at NpsA 0 0))) (.mul (.at GssA 0 0) (.at NssA 0 0))) (.mul (.mul (.mul (.add (.add (.mul (.var 0) (.var 0)) (.mul (.sub (.var 2) (.con (2))) (.var 0))) (.con (1))) (.add (.sub (.mul (.mul (.var 3) (.var 3)) (.mul (.var 0) (.var 0))) (.mul (.sub (.add (.con (1)) (.mul (.var 3) (.var 3))) (.mul (.mul (.var 3) (.var 3)) (.var 2))) (.var 0))) (.con (1)))) (.mul (.add (.add (.mul (.var 1) (.var 1)) (.mul (.sub (.var 2) (.con (2))) (.var 1))) (.con (1))) (.add (.sub (.mul (.mul (.var 3) (.var 3)) (.mul (.var 1) (.var 1))) (.mul (.sub (.add (.con (1)) (.mul (.var 3) (.var 3))) (.mul (.mul (.var 3) (.var 3)) (.var 2))) (.var 1))) (.con (1))))) (.mul (.at XA 0 0) (.at XA 0 0))))
kcheck sz_inv22 : id_inv22.sz 9 17 3
kcheck pc_inv22 : id_inv22.pc
kcheck ck_inv22_00 : id_inv22.zl 9 17 (0, false) (0, false) (bls 3)
kcheck ck_inv22_01 : id_inv22.zl 9 17 (0, false) (1, false) (bls 3)
kcheck ck_inv22_02 : id_inv22.zl 9 17 (0, false) (1, true) (bls 3)
kcheck ck_inv22_03 : id_inv22.zl 9 17 (0, false) (2, false) (bls 3)
kcheck ck_inv22_04 : id_inv22.zl 9 17 (0, false) (2, true) (bls 3)
theorem row_inv22_0 : id_inv22.Row 9 17 3 0 := ⟨ck_inv22_00, ck_inv22_01, ck_inv22_02, ck_inv22_03, ck_inv22_04⟩
kcheck ck_inv22_10 : id_inv22.zl 9 17 (1, false) (0, false) (bls 3)
kcheck ck_inv22_11 : id_inv22.zl 9 17 (1, false) (1, false) (bls 3)
kcheck ck_inv22_12 : id_inv22.zl 9 17 (1, false) (1, true) (bls 3)
kcheck ck_inv22_13 : id_inv22.zl 9 17 (1, false) (2, false) (bls 3)
kcheck ck_inv22_14 : id_inv22.zl 9 17 (1, false) (2, true) (bls 3)
theorem row_inv22_1 : id_inv22.Row 9 17 3 1 := ⟨ck_inv22_10, ck_inv22_11, ck_inv22_12, ck_inv22_13, ck_inv22_14⟩
kcheck ck_inv22_20 : id_inv22.zl 9 17 (2, false) (0, false) (bls 3)
kcheck ck_inv22_21 : id_inv22.zl 9 17 (2, false) (1, false) (bls 3)
kcheck ck_inv22_22 : id_inv22.zl 9 17 (2, false) (1, true) (bls 3)
kcheck ck_inv22_23 : id_inv22.zl 9 17 (2, false) (2, false) (bls 3)
kcheck ck_inv22_24 : id_inv22.zl 9 17 (2, false) (2, true) (bls 3)
theorem row_inv22_2 : id_inv22.Row 9 17 3 2 := ⟨ck_inv22_20, ck_inv22_21, ck_inv22_22, ck_inv22_23, ck_inv22_24⟩
kcheck ck_inv22_30 : id_inv22.zl 9 17 (3, false) (0, false) (bls 3)
kcheck ck_inv22_31 : id_inv22.zl 9 17 (3, false) (1, false) (bls 3)
kcheck ck_inv22_32 : id_inv22.zl 9 17 (3, false) (1, true) (bls 3)
kcheck ck_inv22_33 : id_inv22.zl 9 17 (3, false) (2, false) (bls 3)
kcheck ck_inv22_34 : id_inv22.zl 9 17 (3, false) (2, true) (bls 3)
theorem row_inv22_3 : id_inv22.Row 9 17 3 3 := ⟨ck_inv22_30, ck_inv22_31, ck_inv22_32, ck_inv22_33, ck_inv22_34⟩
kcheck ck_inv22_40 : id_inv22.zl 9 17 (4, false) (0, false) (bls 3)
kcheck ck_inv22_41 : id_inv22.zl 9 17 (4, false) (1, false) (bls 3)
kcheck ck_inv22_42 : id_inv22.zl 9 17 (4, false) (1, true) (bls 3)
kcheck ck_inv22_43 : id_inv22.zl 9 17 (4, false) (2, false) (bls 3)
kcheck ck_inv22_44 : id_inv22.zl 9 17 (4, false) (2, true) (bls 3)
theorem row_inv22_4 : id_inv22.Row 9 17 3 4 := ⟨ck_inv22_40, ck_inv22_41, ck_inv22_42, ck_inv22_43, ck_inv22_44⟩
theorem z_inv22 {R : Type*} [CommRing R] (x : Fin 7 → R) : id_inv22.ev x = 0 :=
  E.done (by norm_num) sz_inv22 pc_inv22 row_inv22_0 row_inv22_1 row_inv22_2 row_inv22_3 row_inv22_4 x
end Ring5
