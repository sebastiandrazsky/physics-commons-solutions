import Ring.Chk
import Ring.PolysA
import Ring.PolysB
set_option Elab.async false
namespace Ring5
/-- identity `yptu` -/
noncomputable def id_yptu : E := (.sub (.mul (.mul (.add (.add (.mul (.var 0) (.var 0)) (.mul (.sub (.var 2) (.con (2))) (.var 0))) (.con (1))) (.add (.sub (.mul (.mul (.var 3) (.var 3)) (.mul (.var 0) (.var 0))) (.mul (.sub (.add (.con (1)) (.mul (.var 3) (.var 3))) (.mul (.mul (.var 3) (.var 3)) (.var 2))) (.var 0))) (.con (1)))) (.sub (.sub (.mul (.sub (.var 0) (.var 1)) (.sub (.mul (.at XA 0 0) (.at yptA 1 0)) (.mul (.at yptA 0 0) (.at XA 1 0)))) (.mul (.con (2)) (.mul (.at XA 0 0) (.at yptA 0 0)))) (.mul (.sub (.var 0) (.var 1)) (.add (.mul (.sub (.var 0) (.var 1)) (.sub (.mul (.at btA 0 0) (.at apA 1 0)) (.mul (.at apA 0 0) (.at btA 1 0)))) (.mul (.at btA 0 0) (.at apA 0 0)))))) (.add (.add (.mul (.sub (.var 0) (.var 1)) (.sub (.mul (.at GtpA 0 0) (.at NttA 0 1)) (.mul (.at apA 0 0) (.at rtA 0 1)))) (.mul (.at GppA 0 0) (.sub (.mul (.sub (.var 0) (.var 1)) (.at NtpA 0 1)) (.mul (.con (2)) (.at NtpA 0 0))))) (.mul (.at GpsA 0 0) (.sub (.mul (.sub (.var 0) (.var 1)) (.at NtsA 0 1)) (.mul (.con (2)) (.at NtsA 0 0))))))
kcheck sz_yptu : id_yptu.sz 9 18 4
kcheck pc_yptu : id_yptu.pc
kcheck ck_yptu_00 : id_yptu.zl 9 18 (0, false) (0, false) (bls 4)
kcheck ck_yptu_01 : id_yptu.zl 9 18 (0, false) (1, false) (bls 4)
kcheck ck_yptu_02 : id_yptu.zl 9 18 (0, false) (1, true) (bls 4)
kcheck ck_yptu_03 : id_yptu.zl 9 18 (0, false) (2, false) (bls 4)
kcheck ck_yptu_04 : id_yptu.zl 9 18 (0, false) (2, true) (bls 4)
theorem row_yptu_0 : id_yptu.Row 9 18 4 0 := ⟨ck_yptu_00, ck_yptu_01, ck_yptu_02, ck_yptu_03, ck_yptu_04⟩
kcheck ck_yptu_10 : id_yptu.zl 9 18 (1, false) (0, false) (bls 4)
kcheck ck_yptu_11 : id_yptu.zl 9 18 (1, false) (1, false) (bls 4)
kcheck ck_yptu_12 : id_yptu.zl 9 18 (1, false) (1, true) (bls 4)
kcheck ck_yptu_13 : id_yptu.zl 9 18 (1, false) (2, false) (bls 4)
kcheck ck_yptu_14 : id_yptu.zl 9 18 (1, false) (2, true) (bls 4)
theorem row_yptu_1 : id_yptu.Row 9 18 4 1 := ⟨ck_yptu_10, ck_yptu_11, ck_yptu_12, ck_yptu_13, ck_yptu_14⟩
kcheck ck_yptu_20 : id_yptu.zl 9 18 (2, false) (0, false) (bls 4)
kcheck ck_yptu_21 : id_yptu.zl 9 18 (2, false) (1, false) (bls 4)
kcheck ck_yptu_22 : id_yptu.zl 9 18 (2, false) (1, true) (bls 4)
kcheck ck_yptu_23 : id_yptu.zl 9 18 (2, false) (2, false) (bls 4)
kcheck ck_yptu_24 : id_yptu.zl 9 18 (2, false) (2, true) (bls 4)
theorem row_yptu_2 : id_yptu.Row 9 18 4 2 := ⟨ck_yptu_20, ck_yptu_21, ck_yptu_22, ck_yptu_23, ck_yptu_24⟩
kcheck ck_yptu_30 : id_yptu.zl 9 18 (3, false) (0, false) (bls 4)
kcheck ck_yptu_31 : id_yptu.zl 9 18 (3, false) (1, false) (bls 4)
kcheck ck_yptu_32 : id_yptu.zl 9 18 (3, false) (1, true) (bls 4)
kcheck ck_yptu_33 : id_yptu.zl 9 18 (3, false) (2, false) (bls 4)
kcheck ck_yptu_34 : id_yptu.zl 9 18 (3, false) (2, true) (bls 4)
theorem row_yptu_3 : id_yptu.Row 9 18 4 3 := ⟨ck_yptu_30, ck_yptu_31, ck_yptu_32, ck_yptu_33, ck_yptu_34⟩
kcheck ck_yptu_40 : id_yptu.zl 9 18 (4, false) (0, false) (bls 4)
kcheck ck_yptu_41 : id_yptu.zl 9 18 (4, false) (1, false) (bls 4)
kcheck ck_yptu_42 : id_yptu.zl 9 18 (4, false) (1, true) (bls 4)
kcheck ck_yptu_43 : id_yptu.zl 9 18 (4, false) (2, false) (bls 4)
kcheck ck_yptu_44 : id_yptu.zl 9 18 (4, false) (2, true) (bls 4)
theorem row_yptu_4 : id_yptu.Row 9 18 4 4 := ⟨ck_yptu_40, ck_yptu_41, ck_yptu_42, ck_yptu_43, ck_yptu_44⟩
theorem z_yptu {R : Type*} [CommRing R] (x : Fin 7 → R) : id_yptu.ev x = 0 :=
  E.done (by norm_num) sz_yptu pc_yptu row_yptu_0 row_yptu_1 row_yptu_2 row_yptu_3 row_yptu_4 x
end Ring5
