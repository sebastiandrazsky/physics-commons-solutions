import Ring.Chk
import Ring.PolysA
import Ring.PolysB
set_option Elab.async false
namespace Ring5
/-- identity `ypsv` -/
noncomputable def id_ypsv : E := (.sub (.mul (.mul (.add (.add (.mul (.var 1) (.var 1)) (.mul (.sub (.var 2) (.con (2))) (.var 1))) (.con (1))) (.add (.sub (.mul (.mul (.var 3) (.var 3)) (.mul (.var 1) (.var 1))) (.mul (.sub (.add (.con (1)) (.mul (.var 3) (.var 3))) (.mul (.mul (.var 3) (.var 3)) (.var 2))) (.var 1))) (.con (1)))) (.sub (.sub (.mul (.sub (.var 0) (.var 1)) (.sub (.mul (.at XA 0 0) (.at ypsA 0 1)) (.mul (.at ypsA 0 0) (.at XA 0 1)))) (.mul (.con (-1)) (.mul (.at XA 0 0) (.at ypsA 0 0)))) (.mul (.mul (.sub (.var 0) (.var 1)) (.sub (.var 0) (.var 1))) (.sub (.mul (.at bsA 0 0) (.at apA 0 1)) (.mul (.at apA 0 0) (.at bsA 0 1)))))) (.add (.add (.mul (.mul (.sub (.var 0) (.var 1)) (.sub (.var 0) (.var 1))) (.sub (.mul (.at GtpA 0 0) (.at NtsA 1 0)) (.mul (.at apA 0 0) (.at rsA 1 0)))) (.mul (.at GppA 0 0) (.at NpsA 1 0))) (.mul (.at GpsA 0 0) (.at NssA 1 0))))
kcheck sz_ypsv : id_ypsv.sz 10 17 3
kcheck pc_ypsv : id_ypsv.pc
kcheck ck_ypsv_00 : id_ypsv.zl 10 17 (0, false) (0, false) (bls 3)
kcheck ck_ypsv_01 : id_ypsv.zl 10 17 (0, false) (1, false) (bls 3)
kcheck ck_ypsv_02 : id_ypsv.zl 10 17 (0, false) (1, true) (bls 3)
kcheck ck_ypsv_03 : id_ypsv.zl 10 17 (0, false) (2, false) (bls 3)
kcheck ck_ypsv_04 : id_ypsv.zl 10 17 (0, false) (2, true) (bls 3)
theorem row_ypsv_0 : id_ypsv.Row 10 17 3 0 := ⟨ck_ypsv_00, ck_ypsv_01, ck_ypsv_02, ck_ypsv_03, ck_ypsv_04⟩
kcheck ck_ypsv_10 : id_ypsv.zl 10 17 (1, false) (0, false) (bls 3)
kcheck ck_ypsv_11 : id_ypsv.zl 10 17 (1, false) (1, false) (bls 3)
kcheck ck_ypsv_12 : id_ypsv.zl 10 17 (1, false) (1, true) (bls 3)
kcheck ck_ypsv_13 : id_ypsv.zl 10 17 (1, false) (2, false) (bls 3)
kcheck ck_ypsv_14 : id_ypsv.zl 10 17 (1, false) (2, true) (bls 3)
theorem row_ypsv_1 : id_ypsv.Row 10 17 3 1 := ⟨ck_ypsv_10, ck_ypsv_11, ck_ypsv_12, ck_ypsv_13, ck_ypsv_14⟩
kcheck ck_ypsv_20 : id_ypsv.zl 10 17 (2, false) (0, false) (bls 3)
kcheck ck_ypsv_21 : id_ypsv.zl 10 17 (2, false) (1, false) (bls 3)
kcheck ck_ypsv_22 : id_ypsv.zl 10 17 (2, false) (1, true) (bls 3)
kcheck ck_ypsv_23 : id_ypsv.zl 10 17 (2, false) (2, false) (bls 3)
kcheck ck_ypsv_24 : id_ypsv.zl 10 17 (2, false) (2, true) (bls 3)
theorem row_ypsv_2 : id_ypsv.Row 10 17 3 2 := ⟨ck_ypsv_20, ck_ypsv_21, ck_ypsv_22, ck_ypsv_23, ck_ypsv_24⟩
kcheck ck_ypsv_30 : id_ypsv.zl 10 17 (3, false) (0, false) (bls 3)
kcheck ck_ypsv_31 : id_ypsv.zl 10 17 (3, false) (1, false) (bls 3)
kcheck ck_ypsv_32 : id_ypsv.zl 10 17 (3, false) (1, true) (bls 3)
kcheck ck_ypsv_33 : id_ypsv.zl 10 17 (3, false) (2, false) (bls 3)
kcheck ck_ypsv_34 : id_ypsv.zl 10 17 (3, false) (2, true) (bls 3)
theorem row_ypsv_3 : id_ypsv.Row 10 17 3 3 := ⟨ck_ypsv_30, ck_ypsv_31, ck_ypsv_32, ck_ypsv_33, ck_ypsv_34⟩
kcheck ck_ypsv_40 : id_ypsv.zl 10 17 (4, false) (0, false) (bls 3)
kcheck ck_ypsv_41 : id_ypsv.zl 10 17 (4, false) (1, false) (bls 3)
kcheck ck_ypsv_42 : id_ypsv.zl 10 17 (4, false) (1, true) (bls 3)
kcheck ck_ypsv_43 : id_ypsv.zl 10 17 (4, false) (2, false) (bls 3)
kcheck ck_ypsv_44 : id_ypsv.zl 10 17 (4, false) (2, true) (bls 3)
theorem row_ypsv_4 : id_ypsv.Row 10 17 3 4 := ⟨ck_ypsv_40, ck_ypsv_41, ck_ypsv_42, ck_ypsv_43, ck_ypsv_44⟩
theorem z_ypsv {R : Type*} [CommRing R] (x : Fin 7 → R) : id_ypsv.ev x = 0 :=
  E.done (by norm_num) sz_ypsv pc_ypsv row_ypsv_0 row_ypsv_1 row_ypsv_2 row_ypsv_3 row_ypsv_4 x
end Ring5
