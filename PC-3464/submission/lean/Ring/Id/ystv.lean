import Ring.Chk
import Ring.PolysA
import Ring.PolysB
set_option Elab.async false
namespace Ring5
/-- identity `ystv` -/
noncomputable def id_ystv : E := (.sub (.mul (.mul (.add (.add (.mul (.var 1) (.var 1)) (.mul (.sub (.var 2) (.con (2))) (.var 1))) (.con (1))) (.add (.sub (.mul (.mul (.var 3) (.var 3)) (.mul (.var 1) (.var 1))) (.mul (.sub (.add (.con (1)) (.mul (.var 3) (.var 3))) (.mul (.mul (.var 3) (.var 3)) (.var 2))) (.var 1))) (.con (1)))) (.sub (.sub (.mul (.sub (.var 0) (.var 1)) (.sub (.mul (.at XA 0 0) (.at ystA 0 1)) (.mul (.at ystA 0 0) (.at XA 0 1)))) (.mul (.con (-2)) (.mul (.at XA 0 0) (.at ystA 0 0)))) (.mul (.sub (.var 0) (.var 1)) (.add (.mul (.sub (.var 0) (.var 1)) (.sub (.mul (.at btA 0 0) (.at asA 0 1)) (.mul (.at asA 0 0) (.at btA 0 1)))) (.mul (.con (-1)) (.mul (.at btA 0 0) (.at asA 0 0))))))) (.add (.add (.mul (.sub (.var 0) (.var 1)) (.sub (.mul (.at GtsA 0 0) (.at NttA 1 0)) (.mul (.at asA 0 0) (.at rtA 1 0)))) (.mul (.at GpsA 0 0) (.sub (.mul (.sub (.var 0) (.var 1)) (.at NtpA 1 0)) (.mul (.con (-2)) (.at NtpA 0 0))))) (.mul (.at GssA 0 0) (.sub (.mul (.sub (.var 0) (.var 1)) (.at NtsA 1 0)) (.mul (.con (-2)) (.at NtsA 0 0))))))
kcheck sz_ystv : id_ystv.sz 11 18 4
kcheck pc_ystv : id_ystv.pc
kcheck ck_ystv_00 : id_ystv.zl 11 18 (0, false) (0, false) (bls 4)
kcheck ck_ystv_01 : id_ystv.zl 11 18 (0, false) (1, false) (bls 4)
kcheck ck_ystv_02 : id_ystv.zl 11 18 (0, false) (1, true) (bls 4)
kcheck ck_ystv_03 : id_ystv.zl 11 18 (0, false) (2, false) (bls 4)
kcheck ck_ystv_04 : id_ystv.zl 11 18 (0, false) (2, true) (bls 4)
theorem row_ystv_0 : id_ystv.Row 11 18 4 0 := ⟨ck_ystv_00, ck_ystv_01, ck_ystv_02, ck_ystv_03, ck_ystv_04⟩
kcheck ck_ystv_10 : id_ystv.zl 11 18 (1, false) (0, false) (bls 4)
kcheck ck_ystv_11 : id_ystv.zl 11 18 (1, false) (1, false) (bls 4)
kcheck ck_ystv_12 : id_ystv.zl 11 18 (1, false) (1, true) (bls 4)
kcheck ck_ystv_13 : id_ystv.zl 11 18 (1, false) (2, false) (bls 4)
kcheck ck_ystv_14 : id_ystv.zl 11 18 (1, false) (2, true) (bls 4)
theorem row_ystv_1 : id_ystv.Row 11 18 4 1 := ⟨ck_ystv_10, ck_ystv_11, ck_ystv_12, ck_ystv_13, ck_ystv_14⟩
kcheck ck_ystv_20 : id_ystv.zl 11 18 (2, false) (0, false) (bls 4)
kcheck ck_ystv_21 : id_ystv.zl 11 18 (2, false) (1, false) (bls 4)
kcheck ck_ystv_22 : id_ystv.zl 11 18 (2, false) (1, true) (bls 4)
kcheck ck_ystv_23 : id_ystv.zl 11 18 (2, false) (2, false) (bls 4)
kcheck ck_ystv_24 : id_ystv.zl 11 18 (2, false) (2, true) (bls 4)
theorem row_ystv_2 : id_ystv.Row 11 18 4 2 := ⟨ck_ystv_20, ck_ystv_21, ck_ystv_22, ck_ystv_23, ck_ystv_24⟩
kcheck ck_ystv_30 : id_ystv.zl 11 18 (3, false) (0, false) (bls 4)
kcheck ck_ystv_31 : id_ystv.zl 11 18 (3, false) (1, false) (bls 4)
kcheck ck_ystv_32 : id_ystv.zl 11 18 (3, false) (1, true) (bls 4)
kcheck ck_ystv_33 : id_ystv.zl 11 18 (3, false) (2, false) (bls 4)
kcheck ck_ystv_34 : id_ystv.zl 11 18 (3, false) (2, true) (bls 4)
theorem row_ystv_3 : id_ystv.Row 11 18 4 3 := ⟨ck_ystv_30, ck_ystv_31, ck_ystv_32, ck_ystv_33, ck_ystv_34⟩
kcheck ck_ystv_40 : id_ystv.zl 11 18 (4, false) (0, false) (bls 4)
kcheck ck_ystv_41 : id_ystv.zl 11 18 (4, false) (1, false) (bls 4)
kcheck ck_ystv_42 : id_ystv.zl 11 18 (4, false) (1, true) (bls 4)
kcheck ck_ystv_43 : id_ystv.zl 11 18 (4, false) (2, false) (bls 4)
kcheck ck_ystv_44 : id_ystv.zl 11 18 (4, false) (2, true) (bls 4)
theorem row_ystv_4 : id_ystv.Row 11 18 4 4 := ⟨ck_ystv_40, ck_ystv_41, ck_ystv_42, ck_ystv_43, ck_ystv_44⟩
theorem z_ystv {R : Type*} [CommRing R] (x : Fin 7 → R) : id_ystv.ev x = 0 :=
  E.done (by norm_num) sz_ystv pc_ystv row_ystv_0 row_ystv_1 row_ystv_2 row_ystv_3 row_ystv_4 x
end Ring5
