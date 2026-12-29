import Ring.Chk
import Ring.PolysA
import Ring.PolysB
set_option Elab.async false
namespace Ring5
/-- identity `inv21` -/
noncomputable def id_inv21 : E := (.add (.add (.mul (.mul (.sub (.var 0) (.var 1)) (.sub (.var 0) (.var 1))) (.sub (.mul (.at GtsA 0 0) (.at NtpA 0 0)) (.mul (.at asA 0 0) (.at rpA 0 0)))) (.mul (.at GpsA 0 0) (.at NppA 0 0))) (.mul (.at GssA 0 0) (.at NpsA 0 0)))
kcheck sz_inv21 : id_inv21.sz 9 17 3
kcheck pc_inv21 : id_inv21.pc
kcheck ck_inv21_00 : id_inv21.zl 9 17 (0, false) (0, false) (bls 3)
kcheck ck_inv21_01 : id_inv21.zl 9 17 (0, false) (1, false) (bls 3)
kcheck ck_inv21_02 : id_inv21.zl 9 17 (0, false) (1, true) (bls 3)
kcheck ck_inv21_03 : id_inv21.zl 9 17 (0, false) (2, false) (bls 3)
kcheck ck_inv21_04 : id_inv21.zl 9 17 (0, false) (2, true) (bls 3)
theorem row_inv21_0 : id_inv21.Row 9 17 3 0 := ⟨ck_inv21_00, ck_inv21_01, ck_inv21_02, ck_inv21_03, ck_inv21_04⟩
kcheck ck_inv21_10 : id_inv21.zl 9 17 (1, false) (0, false) (bls 3)
kcheck ck_inv21_11 : id_inv21.zl 9 17 (1, false) (1, false) (bls 3)
kcheck ck_inv21_12 : id_inv21.zl 9 17 (1, false) (1, true) (bls 3)
kcheck ck_inv21_13 : id_inv21.zl 9 17 (1, false) (2, false) (bls 3)
kcheck ck_inv21_14 : id_inv21.zl 9 17 (1, false) (2, true) (bls 3)
theorem row_inv21_1 : id_inv21.Row 9 17 3 1 := ⟨ck_inv21_10, ck_inv21_11, ck_inv21_12, ck_inv21_13, ck_inv21_14⟩
kcheck ck_inv21_20 : id_inv21.zl 9 17 (2, false) (0, false) (bls 3)
kcheck ck_inv21_21 : id_inv21.zl 9 17 (2, false) (1, false) (bls 3)
kcheck ck_inv21_22 : id_inv21.zl 9 17 (2, false) (1, true) (bls 3)
kcheck ck_inv21_23 : id_inv21.zl 9 17 (2, false) (2, false) (bls 3)
kcheck ck_inv21_24 : id_inv21.zl 9 17 (2, false) (2, true) (bls 3)
theorem row_inv21_2 : id_inv21.Row 9 17 3 2 := ⟨ck_inv21_20, ck_inv21_21, ck_inv21_22, ck_inv21_23, ck_inv21_24⟩
kcheck ck_inv21_30 : id_inv21.zl 9 17 (3, false) (0, false) (bls 3)
kcheck ck_inv21_31 : id_inv21.zl 9 17 (3, false) (1, false) (bls 3)
kcheck ck_inv21_32 : id_inv21.zl 9 17 (3, false) (1, true) (bls 3)
kcheck ck_inv21_33 : id_inv21.zl 9 17 (3, false) (2, false) (bls 3)
kcheck ck_inv21_34 : id_inv21.zl 9 17 (3, false) (2, true) (bls 3)
theorem row_inv21_3 : id_inv21.Row 9 17 3 3 := ⟨ck_inv21_30, ck_inv21_31, ck_inv21_32, ck_inv21_33, ck_inv21_34⟩
kcheck ck_inv21_40 : id_inv21.zl 9 17 (4, false) (0, false) (bls 3)
kcheck ck_inv21_41 : id_inv21.zl 9 17 (4, false) (1, false) (bls 3)
kcheck ck_inv21_42 : id_inv21.zl 9 17 (4, false) (1, true) (bls 3)
kcheck ck_inv21_43 : id_inv21.zl 9 17 (4, false) (2, false) (bls 3)
kcheck ck_inv21_44 : id_inv21.zl 9 17 (4, false) (2, true) (bls 3)
theorem row_inv21_4 : id_inv21.Row 9 17 3 4 := ⟨ck_inv21_40, ck_inv21_41, ck_inv21_42, ck_inv21_43, ck_inv21_44⟩
theorem z_inv21 {R : Type*} [CommRing R] (x : Fin 7 → R) : id_inv21.ev x = 0 :=
  E.done (by norm_num) sz_inv21 pc_inv21 row_inv21_0 row_inv21_1 row_inv21_2 row_inv21_3 row_inv21_4 x
end Ring5
