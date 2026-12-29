import Ring.Chk
import Ring.PolysA
import Ring.PolysB
set_option Elab.async false
namespace Ring5
/-- identity `inv00` -/
noncomputable def id_inv00 : E := (.sub (.add (.sub (.mul (.at GttA 0 0) (.at NttA 0 0)) (.mul (.at atA 0 0) (.at rtA 0 0))) (.mul (.mul (.sub (.var 0) (.var 1)) (.sub (.var 0) (.var 1))) (.add (.mul (.at GtpA 0 0) (.at NtpA 0 0)) (.mul (.at GtsA 0 0) (.at NtsA 0 0))))) (.mul (.mul (.mul (.add (.add (.mul (.var 0) (.var 0)) (.mul (.sub (.var 2) (.con (2))) (.var 0))) (.con (1))) (.add (.sub (.mul (.mul (.var 3) (.var 3)) (.mul (.var 0) (.var 0))) (.mul (.sub (.add (.con (1)) (.mul (.var 3) (.var 3))) (.mul (.mul (.var 3) (.var 3)) (.var 2))) (.var 0))) (.con (1)))) (.mul (.add (.add (.mul (.var 1) (.var 1)) (.mul (.sub (.var 2) (.con (2))) (.var 1))) (.con (1))) (.add (.sub (.mul (.mul (.var 3) (.var 3)) (.mul (.var 1) (.var 1))) (.mul (.sub (.add (.con (1)) (.mul (.var 3) (.var 3))) (.mul (.mul (.var 3) (.var 3)) (.var 2))) (.var 1))) (.con (1))))) (.mul (.at XA 0 0) (.at XA 0 0))))
kcheck sz_inv00 : id_inv00.sz 9 17 3
kcheck pc_inv00 : id_inv00.pc
kcheck ck_inv00_00 : id_inv00.zl 9 17 (0, false) (0, false) (bls 3)
kcheck ck_inv00_01 : id_inv00.zl 9 17 (0, false) (1, false) (bls 3)
kcheck ck_inv00_02 : id_inv00.zl 9 17 (0, false) (1, true) (bls 3)
kcheck ck_inv00_03 : id_inv00.zl 9 17 (0, false) (2, false) (bls 3)
kcheck ck_inv00_04 : id_inv00.zl 9 17 (0, false) (2, true) (bls 3)
theorem row_inv00_0 : id_inv00.Row 9 17 3 0 := ⟨ck_inv00_00, ck_inv00_01, ck_inv00_02, ck_inv00_03, ck_inv00_04⟩
kcheck ck_inv00_10 : id_inv00.zl 9 17 (1, false) (0, false) (bls 3)
kcheck ck_inv00_11 : id_inv00.zl 9 17 (1, false) (1, false) (bls 3)
kcheck ck_inv00_12 : id_inv00.zl 9 17 (1, false) (1, true) (bls 3)
kcheck ck_inv00_13 : id_inv00.zl 9 17 (1, false) (2, false) (bls 3)
kcheck ck_inv00_14 : id_inv00.zl 9 17 (1, false) (2, true) (bls 3)
theorem row_inv00_1 : id_inv00.Row 9 17 3 1 := ⟨ck_inv00_10, ck_inv00_11, ck_inv00_12, ck_inv00_13, ck_inv00_14⟩
kcheck ck_inv00_20 : id_inv00.zl 9 17 (2, false) (0, false) (bls 3)
kcheck ck_inv00_21 : id_inv00.zl 9 17 (2, false) (1, false) (bls 3)
kcheck ck_inv00_22 : id_inv00.zl 9 17 (2, false) (1, true) (bls 3)
kcheck ck_inv00_23 : id_inv00.zl 9 17 (2, false) (2, false) (bls 3)
kcheck ck_inv00_24 : id_inv00.zl 9 17 (2, false) (2, true) (bls 3)
theorem row_inv00_2 : id_inv00.Row 9 17 3 2 := ⟨ck_inv00_20, ck_inv00_21, ck_inv00_22, ck_inv00_23, ck_inv00_24⟩
kcheck ck_inv00_30 : id_inv00.zl 9 17 (3, false) (0, false) (bls 3)
kcheck ck_inv00_31 : id_inv00.zl 9 17 (3, false) (1, false) (bls 3)
kcheck ck_inv00_32 : id_inv00.zl 9 17 (3, false) (1, true) (bls 3)
kcheck ck_inv00_33 : id_inv00.zl 9 17 (3, false) (2, false) (bls 3)
kcheck ck_inv00_34 : id_inv00.zl 9 17 (3, false) (2, true) (bls 3)
theorem row_inv00_3 : id_inv00.Row 9 17 3 3 := ⟨ck_inv00_30, ck_inv00_31, ck_inv00_32, ck_inv00_33, ck_inv00_34⟩
kcheck ck_inv00_40 : id_inv00.zl 9 17 (4, false) (0, false) (bls 3)
kcheck ck_inv00_41 : id_inv00.zl 9 17 (4, false) (1, false) (bls 3)
kcheck ck_inv00_42 : id_inv00.zl 9 17 (4, false) (1, true) (bls 3)
kcheck ck_inv00_43 : id_inv00.zl 9 17 (4, false) (2, false) (bls 3)
kcheck ck_inv00_44 : id_inv00.zl 9 17 (4, false) (2, true) (bls 3)
theorem row_inv00_4 : id_inv00.Row 9 17 3 4 := ⟨ck_inv00_40, ck_inv00_41, ck_inv00_42, ck_inv00_43, ck_inv00_44⟩
theorem z_inv00 {R : Type*} [CommRing R] (x : Fin 7 → R) : id_inv00.ev x = 0 :=
  E.done (by norm_num) sz_inv00 pc_inv00 row_inv00_0 row_inv00_1 row_inv00_2 row_inv00_3 row_inv00_4 x
end Ring5
