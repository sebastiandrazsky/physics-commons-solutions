import Ring.Chk
import Ring.PolysA
import Ring.PolysB
set_option Elab.async false
namespace Ring5
/-- identity `inv02` -/
noncomputable def id_inv02 : E := (.sub (.add (.add (.mul (.at GttA 0 0) (.at NtsA 0 0)) (.mul (.at GtpA 0 0) (.at NpsA 0 0))) (.mul (.at GtsA 0 0) (.at NssA 0 0))) (.mul (.at atA 0 0) (.at rsA 0 0)))
kcheck sz_inv02 : id_inv02.sz 7 16 2
kcheck pc_inv02 : id_inv02.pc
kcheck ck_inv02_00 : id_inv02.zl 7 16 (0, false) (0, false) (bls 2)
kcheck ck_inv02_01 : id_inv02.zl 7 16 (0, false) (1, false) (bls 2)
kcheck ck_inv02_02 : id_inv02.zl 7 16 (0, false) (1, true) (bls 2)
kcheck ck_inv02_03 : id_inv02.zl 7 16 (0, false) (2, false) (bls 2)
kcheck ck_inv02_04 : id_inv02.zl 7 16 (0, false) (2, true) (bls 2)
theorem row_inv02_0 : id_inv02.Row 7 16 2 0 := ⟨ck_inv02_00, ck_inv02_01, ck_inv02_02, ck_inv02_03, ck_inv02_04⟩
kcheck ck_inv02_10 : id_inv02.zl 7 16 (1, false) (0, false) (bls 2)
kcheck ck_inv02_11 : id_inv02.zl 7 16 (1, false) (1, false) (bls 2)
kcheck ck_inv02_12 : id_inv02.zl 7 16 (1, false) (1, true) (bls 2)
kcheck ck_inv02_13 : id_inv02.zl 7 16 (1, false) (2, false) (bls 2)
kcheck ck_inv02_14 : id_inv02.zl 7 16 (1, false) (2, true) (bls 2)
theorem row_inv02_1 : id_inv02.Row 7 16 2 1 := ⟨ck_inv02_10, ck_inv02_11, ck_inv02_12, ck_inv02_13, ck_inv02_14⟩
kcheck ck_inv02_20 : id_inv02.zl 7 16 (2, false) (0, false) (bls 2)
kcheck ck_inv02_21 : id_inv02.zl 7 16 (2, false) (1, false) (bls 2)
kcheck ck_inv02_22 : id_inv02.zl 7 16 (2, false) (1, true) (bls 2)
kcheck ck_inv02_23 : id_inv02.zl 7 16 (2, false) (2, false) (bls 2)
kcheck ck_inv02_24 : id_inv02.zl 7 16 (2, false) (2, true) (bls 2)
theorem row_inv02_2 : id_inv02.Row 7 16 2 2 := ⟨ck_inv02_20, ck_inv02_21, ck_inv02_22, ck_inv02_23, ck_inv02_24⟩
kcheck ck_inv02_30 : id_inv02.zl 7 16 (3, false) (0, false) (bls 2)
kcheck ck_inv02_31 : id_inv02.zl 7 16 (3, false) (1, false) (bls 2)
kcheck ck_inv02_32 : id_inv02.zl 7 16 (3, false) (1, true) (bls 2)
kcheck ck_inv02_33 : id_inv02.zl 7 16 (3, false) (2, false) (bls 2)
kcheck ck_inv02_34 : id_inv02.zl 7 16 (3, false) (2, true) (bls 2)
theorem row_inv02_3 : id_inv02.Row 7 16 2 3 := ⟨ck_inv02_30, ck_inv02_31, ck_inv02_32, ck_inv02_33, ck_inv02_34⟩
kcheck ck_inv02_40 : id_inv02.zl 7 16 (4, false) (0, false) (bls 2)
kcheck ck_inv02_41 : id_inv02.zl 7 16 (4, false) (1, false) (bls 2)
kcheck ck_inv02_42 : id_inv02.zl 7 16 (4, false) (1, true) (bls 2)
kcheck ck_inv02_43 : id_inv02.zl 7 16 (4, false) (2, false) (bls 2)
kcheck ck_inv02_44 : id_inv02.zl 7 16 (4, false) (2, true) (bls 2)
theorem row_inv02_4 : id_inv02.Row 7 16 2 4 := ⟨ck_inv02_40, ck_inv02_41, ck_inv02_42, ck_inv02_43, ck_inv02_44⟩
theorem z_inv02 {R : Type*} [CommRing R] (x : Fin 7 → R) : id_inv02.ev x = 0 :=
  E.done (by norm_num) sz_inv02 pc_inv02 row_inv02_0 row_inv02_1 row_inv02_2 row_inv02_3 row_inv02_4 x
end Ring5
