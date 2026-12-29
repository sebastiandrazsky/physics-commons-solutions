import Ring.Chk
import Ring.PolysA
import Ring.PolysB
set_option Elab.async false
namespace Ring5
/-- identity `ytsv` -/
noncomputable def id_ytsv : E := (.sub (.mul (.mul (.add (.add (.mul (.var 1) (.var 1)) (.mul (.sub (.var 2) (.con (2))) (.var 1))) (.con (1))) (.add (.sub (.mul (.mul (.var 3) (.var 3)) (.mul (.var 1) (.var 1))) (.mul (.sub (.add (.con (1)) (.mul (.var 3) (.var 3))) (.mul (.mul (.var 3) (.var 3)) (.var 2))) (.var 1))) (.con (1)))) (.sub (.sub (.mul (.at XA 0 0) (.at ytsA 0 1)) (.mul (.at ytsA 0 0) (.at XA 0 1))) (.sub (.mul (.at bsA 0 0) (.at atA 0 1)) (.mul (.at atA 0 0) (.at bsA 0 1))))) (.sub (.add (.add (.mul (.at GttA 0 0) (.at NtsA 1 0)) (.mul (.at GtpA 0 0) (.at NpsA 1 0))) (.mul (.at GtsA 0 0) (.at NssA 1 0))) (.mul (.at atA 0 0) (.at rsA 1 0))))
kcheck sz_ytsv : id_ytsv.sz 8 16 2
kcheck pc_ytsv : id_ytsv.pc
kcheck ck_ytsv_00 : id_ytsv.zl 8 16 (0, false) (0, false) (bls 2)
kcheck ck_ytsv_01 : id_ytsv.zl 8 16 (0, false) (1, false) (bls 2)
kcheck ck_ytsv_02 : id_ytsv.zl 8 16 (0, false) (1, true) (bls 2)
kcheck ck_ytsv_03 : id_ytsv.zl 8 16 (0, false) (2, false) (bls 2)
kcheck ck_ytsv_04 : id_ytsv.zl 8 16 (0, false) (2, true) (bls 2)
theorem row_ytsv_0 : id_ytsv.Row 8 16 2 0 := ⟨ck_ytsv_00, ck_ytsv_01, ck_ytsv_02, ck_ytsv_03, ck_ytsv_04⟩
kcheck ck_ytsv_10 : id_ytsv.zl 8 16 (1, false) (0, false) (bls 2)
kcheck ck_ytsv_11 : id_ytsv.zl 8 16 (1, false) (1, false) (bls 2)
kcheck ck_ytsv_12 : id_ytsv.zl 8 16 (1, false) (1, true) (bls 2)
kcheck ck_ytsv_13 : id_ytsv.zl 8 16 (1, false) (2, false) (bls 2)
kcheck ck_ytsv_14 : id_ytsv.zl 8 16 (1, false) (2, true) (bls 2)
theorem row_ytsv_1 : id_ytsv.Row 8 16 2 1 := ⟨ck_ytsv_10, ck_ytsv_11, ck_ytsv_12, ck_ytsv_13, ck_ytsv_14⟩
kcheck ck_ytsv_20 : id_ytsv.zl 8 16 (2, false) (0, false) (bls 2)
kcheck ck_ytsv_21 : id_ytsv.zl 8 16 (2, false) (1, false) (bls 2)
kcheck ck_ytsv_22 : id_ytsv.zl 8 16 (2, false) (1, true) (bls 2)
kcheck ck_ytsv_23 : id_ytsv.zl 8 16 (2, false) (2, false) (bls 2)
kcheck ck_ytsv_24 : id_ytsv.zl 8 16 (2, false) (2, true) (bls 2)
theorem row_ytsv_2 : id_ytsv.Row 8 16 2 2 := ⟨ck_ytsv_20, ck_ytsv_21, ck_ytsv_22, ck_ytsv_23, ck_ytsv_24⟩
kcheck ck_ytsv_30 : id_ytsv.zl 8 16 (3, false) (0, false) (bls 2)
kcheck ck_ytsv_31 : id_ytsv.zl 8 16 (3, false) (1, false) (bls 2)
kcheck ck_ytsv_32 : id_ytsv.zl 8 16 (3, false) (1, true) (bls 2)
kcheck ck_ytsv_33 : id_ytsv.zl 8 16 (3, false) (2, false) (bls 2)
kcheck ck_ytsv_34 : id_ytsv.zl 8 16 (3, false) (2, true) (bls 2)
theorem row_ytsv_3 : id_ytsv.Row 8 16 2 3 := ⟨ck_ytsv_30, ck_ytsv_31, ck_ytsv_32, ck_ytsv_33, ck_ytsv_34⟩
kcheck ck_ytsv_40 : id_ytsv.zl 8 16 (4, false) (0, false) (bls 2)
kcheck ck_ytsv_41 : id_ytsv.zl 8 16 (4, false) (1, false) (bls 2)
kcheck ck_ytsv_42 : id_ytsv.zl 8 16 (4, false) (1, true) (bls 2)
kcheck ck_ytsv_43 : id_ytsv.zl 8 16 (4, false) (2, false) (bls 2)
kcheck ck_ytsv_44 : id_ytsv.zl 8 16 (4, false) (2, true) (bls 2)
theorem row_ytsv_4 : id_ytsv.Row 8 16 2 4 := ⟨ck_ytsv_40, ck_ytsv_41, ck_ytsv_42, ck_ytsv_43, ck_ytsv_44⟩
theorem z_ytsv {R : Type*} [CommRing R] (x : Fin 7 → R) : id_ytsv.ev x = 0 :=
  E.done (by norm_num) sz_ytsv pc_ytsv row_ytsv_0 row_ytsv_1 row_ytsv_2 row_ytsv_3 row_ytsv_4 x
end Ring5
