import Ring.Chk
import Ring.PolysA
import Ring.PolysB
set_option Elab.async false
namespace Ring5
/-- identity `yptv` -/
noncomputable def id_yptv : E := (.sub (.mul (.mul (.add (.add (.mul (.var 1) (.var 1)) (.mul (.sub (.var 2) (.con (2))) (.var 1))) (.con (1))) (.add (.sub (.mul (.mul (.var 3) (.var 3)) (.mul (.var 1) (.var 1))) (.mul (.sub (.add (.con (1)) (.mul (.var 3) (.var 3))) (.mul (.mul (.var 3) (.var 3)) (.var 2))) (.var 1))) (.con (1)))) (.sub (.sub (.mul (.sub (.var 0) (.var 1)) (.sub (.mul (.at XA 0 0) (.at yptA 0 1)) (.mul (.at yptA 0 0) (.at XA 0 1)))) (.mul (.con (-2)) (.mul (.at XA 0 0) (.at yptA 0 0)))) (.mul (.sub (.var 0) (.var 1)) (.add (.mul (.sub (.var 0) (.var 1)) (.sub (.mul (.at btA 0 0) (.at apA 0 1)) (.mul (.at apA 0 0) (.at btA 0 1)))) (.mul (.con (-1)) (.mul (.at btA 0 0) (.at apA 0 0))))))) (.add (.add (.mul (.sub (.var 0) (.var 1)) (.sub (.mul (.at GtpA 0 0) (.at NttA 1 0)) (.mul (.at apA 0 0) (.at rtA 1 0)))) (.mul (.at GppA 0 0) (.sub (.mul (.sub (.var 0) (.var 1)) (.at NtpA 1 0)) (.mul (.con (-2)) (.at NtpA 0 0))))) (.mul (.at GpsA 0 0) (.sub (.mul (.sub (.var 0) (.var 1)) (.at NtsA 1 0)) (.mul (.con (-2)) (.at NtsA 0 0))))))
kcheck sz_yptv : id_yptv.sz 11 18 4
kcheck pc_yptv : id_yptv.pc
kcheck ck_yptv_00 : id_yptv.zl 11 18 (0, false) (0, false) (bls 4)
kcheck ck_yptv_01 : id_yptv.zl 11 18 (0, false) (1, false) (bls 4)
kcheck ck_yptv_02 : id_yptv.zl 11 18 (0, false) (1, true) (bls 4)
kcheck ck_yptv_03 : id_yptv.zl 11 18 (0, false) (2, false) (bls 4)
kcheck ck_yptv_04 : id_yptv.zl 11 18 (0, false) (2, true) (bls 4)
theorem row_yptv_0 : id_yptv.Row 11 18 4 0 := ⟨ck_yptv_00, ck_yptv_01, ck_yptv_02, ck_yptv_03, ck_yptv_04⟩
kcheck ck_yptv_10 : id_yptv.zl 11 18 (1, false) (0, false) (bls 4)
kcheck ck_yptv_11 : id_yptv.zl 11 18 (1, false) (1, false) (bls 4)
kcheck ck_yptv_12 : id_yptv.zl 11 18 (1, false) (1, true) (bls 4)
kcheck ck_yptv_13 : id_yptv.zl 11 18 (1, false) (2, false) (bls 4)
kcheck ck_yptv_14 : id_yptv.zl 11 18 (1, false) (2, true) (bls 4)
theorem row_yptv_1 : id_yptv.Row 11 18 4 1 := ⟨ck_yptv_10, ck_yptv_11, ck_yptv_12, ck_yptv_13, ck_yptv_14⟩
kcheck ck_yptv_20 : id_yptv.zl 11 18 (2, false) (0, false) (bls 4)
kcheck ck_yptv_21 : id_yptv.zl 11 18 (2, false) (1, false) (bls 4)
kcheck ck_yptv_22 : id_yptv.zl 11 18 (2, false) (1, true) (bls 4)
kcheck ck_yptv_23 : id_yptv.zl 11 18 (2, false) (2, false) (bls 4)
kcheck ck_yptv_24 : id_yptv.zl 11 18 (2, false) (2, true) (bls 4)
theorem row_yptv_2 : id_yptv.Row 11 18 4 2 := ⟨ck_yptv_20, ck_yptv_21, ck_yptv_22, ck_yptv_23, ck_yptv_24⟩
kcheck ck_yptv_30 : id_yptv.zl 11 18 (3, false) (0, false) (bls 4)
kcheck ck_yptv_31 : id_yptv.zl 11 18 (3, false) (1, false) (bls 4)
kcheck ck_yptv_32 : id_yptv.zl 11 18 (3, false) (1, true) (bls 4)
kcheck ck_yptv_33 : id_yptv.zl 11 18 (3, false) (2, false) (bls 4)
kcheck ck_yptv_34 : id_yptv.zl 11 18 (3, false) (2, true) (bls 4)
theorem row_yptv_3 : id_yptv.Row 11 18 4 3 := ⟨ck_yptv_30, ck_yptv_31, ck_yptv_32, ck_yptv_33, ck_yptv_34⟩
kcheck ck_yptv_40 : id_yptv.zl 11 18 (4, false) (0, false) (bls 4)
kcheck ck_yptv_41 : id_yptv.zl 11 18 (4, false) (1, false) (bls 4)
kcheck ck_yptv_42 : id_yptv.zl 11 18 (4, false) (1, true) (bls 4)
kcheck ck_yptv_43 : id_yptv.zl 11 18 (4, false) (2, false) (bls 4)
kcheck ck_yptv_44 : id_yptv.zl 11 18 (4, false) (2, true) (bls 4)
theorem row_yptv_4 : id_yptv.Row 11 18 4 4 := ⟨ck_yptv_40, ck_yptv_41, ck_yptv_42, ck_yptv_43, ck_yptv_44⟩
theorem z_yptv {R : Type*} [CommRing R] (x : Fin 7 → R) : id_yptv.ev x = 0 :=
  E.done (by norm_num) sz_yptv pc_yptv row_yptv_0 row_yptv_1 row_yptv_2 row_yptv_3 row_yptv_4 x
end Ring5
