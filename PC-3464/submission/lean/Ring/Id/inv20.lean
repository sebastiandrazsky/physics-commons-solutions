import Ring.Chk
import Ring.PolysA
import Ring.PolysB
set_option Elab.async false
namespace Ring5
/-- identity `inv20` -/
noncomputable def id_inv20 : E := (.add (.add (.sub (.mul (.at GtsA 0 0) (.at NttA 0 0)) (.mul (.at asA 0 0) (.at rtA 0 0))) (.mul (.at GpsA 0 0) (.at NtpA 0 0))) (.mul (.at GssA 0 0) (.at NtsA 0 0)))
kcheck sz_inv20 : id_inv20.sz 9 18 4
kcheck pc_inv20 : id_inv20.pc
kcheck ck_inv20_00 : id_inv20.zl 9 18 (0, false) (0, false) (bls 4)
kcheck ck_inv20_01 : id_inv20.zl 9 18 (0, false) (1, false) (bls 4)
kcheck ck_inv20_02 : id_inv20.zl 9 18 (0, false) (1, true) (bls 4)
kcheck ck_inv20_03 : id_inv20.zl 9 18 (0, false) (2, false) (bls 4)
kcheck ck_inv20_04 : id_inv20.zl 9 18 (0, false) (2, true) (bls 4)
theorem row_inv20_0 : id_inv20.Row 9 18 4 0 := ⟨ck_inv20_00, ck_inv20_01, ck_inv20_02, ck_inv20_03, ck_inv20_04⟩
kcheck ck_inv20_10 : id_inv20.zl 9 18 (1, false) (0, false) (bls 4)
kcheck ck_inv20_11 : id_inv20.zl 9 18 (1, false) (1, false) (bls 4)
kcheck ck_inv20_12 : id_inv20.zl 9 18 (1, false) (1, true) (bls 4)
kcheck ck_inv20_13 : id_inv20.zl 9 18 (1, false) (2, false) (bls 4)
kcheck ck_inv20_14 : id_inv20.zl 9 18 (1, false) (2, true) (bls 4)
theorem row_inv20_1 : id_inv20.Row 9 18 4 1 := ⟨ck_inv20_10, ck_inv20_11, ck_inv20_12, ck_inv20_13, ck_inv20_14⟩
kcheck ck_inv20_20 : id_inv20.zl 9 18 (2, false) (0, false) (bls 4)
kcheck ck_inv20_21 : id_inv20.zl 9 18 (2, false) (1, false) (bls 4)
kcheck ck_inv20_22 : id_inv20.zl 9 18 (2, false) (1, true) (bls 4)
kcheck ck_inv20_23 : id_inv20.zl 9 18 (2, false) (2, false) (bls 4)
kcheck ck_inv20_24 : id_inv20.zl 9 18 (2, false) (2, true) (bls 4)
theorem row_inv20_2 : id_inv20.Row 9 18 4 2 := ⟨ck_inv20_20, ck_inv20_21, ck_inv20_22, ck_inv20_23, ck_inv20_24⟩
kcheck ck_inv20_30 : id_inv20.zl 9 18 (3, false) (0, false) (bls 4)
kcheck ck_inv20_31 : id_inv20.zl 9 18 (3, false) (1, false) (bls 4)
kcheck ck_inv20_32 : id_inv20.zl 9 18 (3, false) (1, true) (bls 4)
kcheck ck_inv20_33 : id_inv20.zl 9 18 (3, false) (2, false) (bls 4)
kcheck ck_inv20_34 : id_inv20.zl 9 18 (3, false) (2, true) (bls 4)
theorem row_inv20_3 : id_inv20.Row 9 18 4 3 := ⟨ck_inv20_30, ck_inv20_31, ck_inv20_32, ck_inv20_33, ck_inv20_34⟩
kcheck ck_inv20_40 : id_inv20.zl 9 18 (4, false) (0, false) (bls 4)
kcheck ck_inv20_41 : id_inv20.zl 9 18 (4, false) (1, false) (bls 4)
kcheck ck_inv20_42 : id_inv20.zl 9 18 (4, false) (1, true) (bls 4)
kcheck ck_inv20_43 : id_inv20.zl 9 18 (4, false) (2, false) (bls 4)
kcheck ck_inv20_44 : id_inv20.zl 9 18 (4, false) (2, true) (bls 4)
theorem row_inv20_4 : id_inv20.Row 9 18 4 4 := ⟨ck_inv20_40, ck_inv20_41, ck_inv20_42, ck_inv20_43, ck_inv20_44⟩
theorem z_inv20 {R : Type*} [CommRing R] (x : Fin 7 → R) : id_inv20.ev x = 0 :=
  E.done (by norm_num) sz_inv20 pc_inv20 row_inv20_0 row_inv20_1 row_inv20_2 row_inv20_3 row_inv20_4 x
end Ring5
