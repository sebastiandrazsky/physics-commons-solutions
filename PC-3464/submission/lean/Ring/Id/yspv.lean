import Ring.Chk
import Ring.PolysA
import Ring.PolysB
set_option Elab.async false
namespace Ring5
/-- identity `yspv` -/
noncomputable def id_yspv : E := (.sub (.mul (.mul (.add (.add (.mul (.var 1) (.var 1)) (.mul (.sub (.var 2) (.con (2))) (.var 1))) (.con (1))) (.add (.sub (.mul (.mul (.var 3) (.var 3)) (.mul (.var 1) (.var 1))) (.mul (.sub (.add (.con (1)) (.mul (.var 3) (.var 3))) (.mul (.mul (.var 3) (.var 3)) (.var 2))) (.var 1))) (.con (1)))) (.sub (.sub (.mul (.sub (.var 0) (.var 1)) (.sub (.mul (.at XA 0 0) (.at yspA 0 1)) (.mul (.at yspA 0 0) (.at XA 0 1)))) (.mul (.con (-1)) (.mul (.at XA 0 0) (.at yspA 0 0)))) (.mul (.mul (.sub (.var 0) (.var 1)) (.sub (.var 0) (.var 1))) (.sub (.mul (.at bpA 0 0) (.at asA 0 1)) (.mul (.at asA 0 0) (.at bpA 0 1)))))) (.add (.add (.mul (.mul (.sub (.var 0) (.var 1)) (.sub (.var 0) (.var 1))) (.sub (.mul (.at GtsA 0 0) (.at NtpA 1 0)) (.mul (.at asA 0 0) (.at rpA 1 0)))) (.mul (.at GpsA 0 0) (.at NppA 1 0))) (.mul (.at GssA 0 0) (.at NpsA 1 0))))
kcheck sz_yspv : id_yspv.sz 10 17 3
kcheck pc_yspv : id_yspv.pc
kcheck ck_yspv_00 : id_yspv.zl 10 17 (0, false) (0, false) (bls 3)
kcheck ck_yspv_01 : id_yspv.zl 10 17 (0, false) (1, false) (bls 3)
kcheck ck_yspv_02 : id_yspv.zl 10 17 (0, false) (1, true) (bls 3)
kcheck ck_yspv_03 : id_yspv.zl 10 17 (0, false) (2, false) (bls 3)
kcheck ck_yspv_04 : id_yspv.zl 10 17 (0, false) (2, true) (bls 3)
theorem row_yspv_0 : id_yspv.Row 10 17 3 0 := ⟨ck_yspv_00, ck_yspv_01, ck_yspv_02, ck_yspv_03, ck_yspv_04⟩
kcheck ck_yspv_10 : id_yspv.zl 10 17 (1, false) (0, false) (bls 3)
kcheck ck_yspv_11 : id_yspv.zl 10 17 (1, false) (1, false) (bls 3)
kcheck ck_yspv_12 : id_yspv.zl 10 17 (1, false) (1, true) (bls 3)
kcheck ck_yspv_13 : id_yspv.zl 10 17 (1, false) (2, false) (bls 3)
kcheck ck_yspv_14 : id_yspv.zl 10 17 (1, false) (2, true) (bls 3)
theorem row_yspv_1 : id_yspv.Row 10 17 3 1 := ⟨ck_yspv_10, ck_yspv_11, ck_yspv_12, ck_yspv_13, ck_yspv_14⟩
kcheck ck_yspv_20 : id_yspv.zl 10 17 (2, false) (0, false) (bls 3)
kcheck ck_yspv_21 : id_yspv.zl 10 17 (2, false) (1, false) (bls 3)
kcheck ck_yspv_22 : id_yspv.zl 10 17 (2, false) (1, true) (bls 3)
kcheck ck_yspv_23 : id_yspv.zl 10 17 (2, false) (2, false) (bls 3)
kcheck ck_yspv_24 : id_yspv.zl 10 17 (2, false) (2, true) (bls 3)
theorem row_yspv_2 : id_yspv.Row 10 17 3 2 := ⟨ck_yspv_20, ck_yspv_21, ck_yspv_22, ck_yspv_23, ck_yspv_24⟩
kcheck ck_yspv_30 : id_yspv.zl 10 17 (3, false) (0, false) (bls 3)
kcheck ck_yspv_31 : id_yspv.zl 10 17 (3, false) (1, false) (bls 3)
kcheck ck_yspv_32 : id_yspv.zl 10 17 (3, false) (1, true) (bls 3)
kcheck ck_yspv_33 : id_yspv.zl 10 17 (3, false) (2, false) (bls 3)
kcheck ck_yspv_34 : id_yspv.zl 10 17 (3, false) (2, true) (bls 3)
theorem row_yspv_3 : id_yspv.Row 10 17 3 3 := ⟨ck_yspv_30, ck_yspv_31, ck_yspv_32, ck_yspv_33, ck_yspv_34⟩
kcheck ck_yspv_40 : id_yspv.zl 10 17 (4, false) (0, false) (bls 3)
kcheck ck_yspv_41 : id_yspv.zl 10 17 (4, false) (1, false) (bls 3)
kcheck ck_yspv_42 : id_yspv.zl 10 17 (4, false) (1, true) (bls 3)
kcheck ck_yspv_43 : id_yspv.zl 10 17 (4, false) (2, false) (bls 3)
kcheck ck_yspv_44 : id_yspv.zl 10 17 (4, false) (2, true) (bls 3)
theorem row_yspv_4 : id_yspv.Row 10 17 3 4 := ⟨ck_yspv_40, ck_yspv_41, ck_yspv_42, ck_yspv_43, ck_yspv_44⟩
theorem z_yspv {R : Type*} [CommRing R] (x : Fin 7 → R) : id_yspv.ev x = 0 :=
  E.done (by norm_num) sz_yspv pc_yspv row_yspv_0 row_yspv_1 row_yspv_2 row_yspv_3 row_yspv_4 x
end Ring5
