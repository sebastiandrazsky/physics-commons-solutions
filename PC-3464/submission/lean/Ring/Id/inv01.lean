import Ring.Chk
import Ring.PolysA
import Ring.PolysB
set_option Elab.async false
namespace Ring5
/-- identity `inv01` -/
noncomputable def id_inv01 : E := (.sub (.add (.add (.mul (.at GttA 0 0) (.at NtpA 0 0)) (.mul (.at GtpA 0 0) (.at NppA 0 0))) (.mul (.at GtsA 0 0) (.at NpsA 0 0))) (.mul (.at atA 0 0) (.at rpA 0 0)))
kcheck sz_inv01 : id_inv01.sz 7 16 2
kcheck pc_inv01 : id_inv01.pc
kcheck ck_inv01_00 : id_inv01.zl 7 16 (0, false) (0, false) (bls 2)
kcheck ck_inv01_01 : id_inv01.zl 7 16 (0, false) (1, false) (bls 2)
kcheck ck_inv01_02 : id_inv01.zl 7 16 (0, false) (1, true) (bls 2)
kcheck ck_inv01_03 : id_inv01.zl 7 16 (0, false) (2, false) (bls 2)
kcheck ck_inv01_04 : id_inv01.zl 7 16 (0, false) (2, true) (bls 2)
theorem row_inv01_0 : id_inv01.Row 7 16 2 0 := ⟨ck_inv01_00, ck_inv01_01, ck_inv01_02, ck_inv01_03, ck_inv01_04⟩
kcheck ck_inv01_10 : id_inv01.zl 7 16 (1, false) (0, false) (bls 2)
kcheck ck_inv01_11 : id_inv01.zl 7 16 (1, false) (1, false) (bls 2)
kcheck ck_inv01_12 : id_inv01.zl 7 16 (1, false) (1, true) (bls 2)
kcheck ck_inv01_13 : id_inv01.zl 7 16 (1, false) (2, false) (bls 2)
kcheck ck_inv01_14 : id_inv01.zl 7 16 (1, false) (2, true) (bls 2)
theorem row_inv01_1 : id_inv01.Row 7 16 2 1 := ⟨ck_inv01_10, ck_inv01_11, ck_inv01_12, ck_inv01_13, ck_inv01_14⟩
kcheck ck_inv01_20 : id_inv01.zl 7 16 (2, false) (0, false) (bls 2)
kcheck ck_inv01_21 : id_inv01.zl 7 16 (2, false) (1, false) (bls 2)
kcheck ck_inv01_22 : id_inv01.zl 7 16 (2, false) (1, true) (bls 2)
kcheck ck_inv01_23 : id_inv01.zl 7 16 (2, false) (2, false) (bls 2)
kcheck ck_inv01_24 : id_inv01.zl 7 16 (2, false) (2, true) (bls 2)
theorem row_inv01_2 : id_inv01.Row 7 16 2 2 := ⟨ck_inv01_20, ck_inv01_21, ck_inv01_22, ck_inv01_23, ck_inv01_24⟩
kcheck ck_inv01_30 : id_inv01.zl 7 16 (3, false) (0, false) (bls 2)
kcheck ck_inv01_31 : id_inv01.zl 7 16 (3, false) (1, false) (bls 2)
kcheck ck_inv01_32 : id_inv01.zl 7 16 (3, false) (1, true) (bls 2)
kcheck ck_inv01_33 : id_inv01.zl 7 16 (3, false) (2, false) (bls 2)
kcheck ck_inv01_34 : id_inv01.zl 7 16 (3, false) (2, true) (bls 2)
theorem row_inv01_3 : id_inv01.Row 7 16 2 3 := ⟨ck_inv01_30, ck_inv01_31, ck_inv01_32, ck_inv01_33, ck_inv01_34⟩
kcheck ck_inv01_40 : id_inv01.zl 7 16 (4, false) (0, false) (bls 2)
kcheck ck_inv01_41 : id_inv01.zl 7 16 (4, false) (1, false) (bls 2)
kcheck ck_inv01_42 : id_inv01.zl 7 16 (4, false) (1, true) (bls 2)
kcheck ck_inv01_43 : id_inv01.zl 7 16 (4, false) (2, false) (bls 2)
kcheck ck_inv01_44 : id_inv01.zl 7 16 (4, false) (2, true) (bls 2)
theorem row_inv01_4 : id_inv01.Row 7 16 2 4 := ⟨ck_inv01_40, ck_inv01_41, ck_inv01_42, ck_inv01_43, ck_inv01_44⟩
theorem z_inv01 {R : Type*} [CommRing R] (x : Fin 7 → R) : id_inv01.ev x = 0 :=
  E.done (by norm_num) sz_inv01 pc_inv01 row_inv01_0 row_inv01_1 row_inv01_2 row_inv01_3 row_inv01_4 x
end Ring5
