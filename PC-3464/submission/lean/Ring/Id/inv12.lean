import Ring.Chk
import Ring.PolysA
import Ring.PolysB
set_option Elab.async false
namespace Ring5
/-- identity `inv12` -/
noncomputable def id_inv12 : E := (.add (.add (.mul (.mul (.sub (.var 0) (.var 1)) (.sub (.var 0) (.var 1))) (.sub (.mul (.at GtpA 0 0) (.at NtsA 0 0)) (.mul (.at apA 0 0) (.at rsA 0 0)))) (.mul (.at GppA 0 0) (.at NpsA 0 0))) (.mul (.at GpsA 0 0) (.at NssA 0 0)))
kcheck sz_inv12 : id_inv12.sz 9 17 3
kcheck pc_inv12 : id_inv12.pc
kcheck ck_inv12_00 : id_inv12.zl 9 17 (0, false) (0, false) (bls 3)
kcheck ck_inv12_01 : id_inv12.zl 9 17 (0, false) (1, false) (bls 3)
kcheck ck_inv12_02 : id_inv12.zl 9 17 (0, false) (1, true) (bls 3)
kcheck ck_inv12_03 : id_inv12.zl 9 17 (0, false) (2, false) (bls 3)
kcheck ck_inv12_04 : id_inv12.zl 9 17 (0, false) (2, true) (bls 3)
theorem row_inv12_0 : id_inv12.Row 9 17 3 0 := ⟨ck_inv12_00, ck_inv12_01, ck_inv12_02, ck_inv12_03, ck_inv12_04⟩
kcheck ck_inv12_10 : id_inv12.zl 9 17 (1, false) (0, false) (bls 3)
kcheck ck_inv12_11 : id_inv12.zl 9 17 (1, false) (1, false) (bls 3)
kcheck ck_inv12_12 : id_inv12.zl 9 17 (1, false) (1, true) (bls 3)
kcheck ck_inv12_13 : id_inv12.zl 9 17 (1, false) (2, false) (bls 3)
kcheck ck_inv12_14 : id_inv12.zl 9 17 (1, false) (2, true) (bls 3)
theorem row_inv12_1 : id_inv12.Row 9 17 3 1 := ⟨ck_inv12_10, ck_inv12_11, ck_inv12_12, ck_inv12_13, ck_inv12_14⟩
kcheck ck_inv12_20 : id_inv12.zl 9 17 (2, false) (0, false) (bls 3)
kcheck ck_inv12_21 : id_inv12.zl 9 17 (2, false) (1, false) (bls 3)
kcheck ck_inv12_22 : id_inv12.zl 9 17 (2, false) (1, true) (bls 3)
kcheck ck_inv12_23 : id_inv12.zl 9 17 (2, false) (2, false) (bls 3)
kcheck ck_inv12_24 : id_inv12.zl 9 17 (2, false) (2, true) (bls 3)
theorem row_inv12_2 : id_inv12.Row 9 17 3 2 := ⟨ck_inv12_20, ck_inv12_21, ck_inv12_22, ck_inv12_23, ck_inv12_24⟩
kcheck ck_inv12_30 : id_inv12.zl 9 17 (3, false) (0, false) (bls 3)
kcheck ck_inv12_31 : id_inv12.zl 9 17 (3, false) (1, false) (bls 3)
kcheck ck_inv12_32 : id_inv12.zl 9 17 (3, false) (1, true) (bls 3)
kcheck ck_inv12_33 : id_inv12.zl 9 17 (3, false) (2, false) (bls 3)
kcheck ck_inv12_34 : id_inv12.zl 9 17 (3, false) (2, true) (bls 3)
theorem row_inv12_3 : id_inv12.Row 9 17 3 3 := ⟨ck_inv12_30, ck_inv12_31, ck_inv12_32, ck_inv12_33, ck_inv12_34⟩
kcheck ck_inv12_40 : id_inv12.zl 9 17 (4, false) (0, false) (bls 3)
kcheck ck_inv12_41 : id_inv12.zl 9 17 (4, false) (1, false) (bls 3)
kcheck ck_inv12_42 : id_inv12.zl 9 17 (4, false) (1, true) (bls 3)
kcheck ck_inv12_43 : id_inv12.zl 9 17 (4, false) (2, false) (bls 3)
kcheck ck_inv12_44 : id_inv12.zl 9 17 (4, false) (2, true) (bls 3)
theorem row_inv12_4 : id_inv12.Row 9 17 3 4 := ⟨ck_inv12_40, ck_inv12_41, ck_inv12_42, ck_inv12_43, ck_inv12_44⟩
theorem z_inv12 {R : Type*} [CommRing R] (x : Fin 7 → R) : id_inv12.ev x = 0 :=
  E.done (by norm_num) sz_inv12 pc_inv12 row_inv12_0 row_inv12_1 row_inv12_2 row_inv12_3 row_inv12_4 x
end Ring5
