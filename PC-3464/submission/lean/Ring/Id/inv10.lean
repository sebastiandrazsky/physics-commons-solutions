import Ring.Chk
import Ring.PolysA
import Ring.PolysB
set_option Elab.async false
namespace Ring5
/-- identity `inv10` -/
noncomputable def id_inv10 : E := (.add (.add (.sub (.mul (.at GtpA 0 0) (.at NttA 0 0)) (.mul (.at apA 0 0) (.at rtA 0 0))) (.mul (.at GppA 0 0) (.at NtpA 0 0))) (.mul (.at GpsA 0 0) (.at NtsA 0 0)))
kcheck sz_inv10 : id_inv10.sz 9 18 4
kcheck pc_inv10 : id_inv10.pc
kcheck ck_inv10_00 : id_inv10.zl 9 18 (0, false) (0, false) (bls 4)
kcheck ck_inv10_01 : id_inv10.zl 9 18 (0, false) (1, false) (bls 4)
kcheck ck_inv10_02 : id_inv10.zl 9 18 (0, false) (1, true) (bls 4)
kcheck ck_inv10_03 : id_inv10.zl 9 18 (0, false) (2, false) (bls 4)
kcheck ck_inv10_04 : id_inv10.zl 9 18 (0, false) (2, true) (bls 4)
theorem row_inv10_0 : id_inv10.Row 9 18 4 0 := ⟨ck_inv10_00, ck_inv10_01, ck_inv10_02, ck_inv10_03, ck_inv10_04⟩
kcheck ck_inv10_10 : id_inv10.zl 9 18 (1, false) (0, false) (bls 4)
kcheck ck_inv10_11 : id_inv10.zl 9 18 (1, false) (1, false) (bls 4)
kcheck ck_inv10_12 : id_inv10.zl 9 18 (1, false) (1, true) (bls 4)
kcheck ck_inv10_13 : id_inv10.zl 9 18 (1, false) (2, false) (bls 4)
kcheck ck_inv10_14 : id_inv10.zl 9 18 (1, false) (2, true) (bls 4)
theorem row_inv10_1 : id_inv10.Row 9 18 4 1 := ⟨ck_inv10_10, ck_inv10_11, ck_inv10_12, ck_inv10_13, ck_inv10_14⟩
kcheck ck_inv10_20 : id_inv10.zl 9 18 (2, false) (0, false) (bls 4)
kcheck ck_inv10_21 : id_inv10.zl 9 18 (2, false) (1, false) (bls 4)
kcheck ck_inv10_22 : id_inv10.zl 9 18 (2, false) (1, true) (bls 4)
kcheck ck_inv10_23 : id_inv10.zl 9 18 (2, false) (2, false) (bls 4)
kcheck ck_inv10_24 : id_inv10.zl 9 18 (2, false) (2, true) (bls 4)
theorem row_inv10_2 : id_inv10.Row 9 18 4 2 := ⟨ck_inv10_20, ck_inv10_21, ck_inv10_22, ck_inv10_23, ck_inv10_24⟩
kcheck ck_inv10_30 : id_inv10.zl 9 18 (3, false) (0, false) (bls 4)
kcheck ck_inv10_31 : id_inv10.zl 9 18 (3, false) (1, false) (bls 4)
kcheck ck_inv10_32 : id_inv10.zl 9 18 (3, false) (1, true) (bls 4)
kcheck ck_inv10_33 : id_inv10.zl 9 18 (3, false) (2, false) (bls 4)
kcheck ck_inv10_34 : id_inv10.zl 9 18 (3, false) (2, true) (bls 4)
theorem row_inv10_3 : id_inv10.Row 9 18 4 3 := ⟨ck_inv10_30, ck_inv10_31, ck_inv10_32, ck_inv10_33, ck_inv10_34⟩
kcheck ck_inv10_40 : id_inv10.zl 9 18 (4, false) (0, false) (bls 4)
kcheck ck_inv10_41 : id_inv10.zl 9 18 (4, false) (1, false) (bls 4)
kcheck ck_inv10_42 : id_inv10.zl 9 18 (4, false) (1, true) (bls 4)
kcheck ck_inv10_43 : id_inv10.zl 9 18 (4, false) (2, false) (bls 4)
kcheck ck_inv10_44 : id_inv10.zl 9 18 (4, false) (2, true) (bls 4)
theorem row_inv10_4 : id_inv10.Row 9 18 4 4 := ⟨ck_inv10_40, ck_inv10_41, ck_inv10_42, ck_inv10_43, ck_inv10_44⟩
theorem z_inv10 {R : Type*} [CommRing R] (x : Fin 7 → R) : id_inv10.ev x = 0 :=
  E.done (by norm_num) sz_inv10 pc_inv10 row_inv10_0 row_inv10_1 row_inv10_2 row_inv10_3 row_inv10_4 x
end Ring5
