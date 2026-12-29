import Ring.Chk
import Ring.PolysA
import Ring.PolysB
set_option Elab.async false
namespace Ring5
/-- identity `r0` -/
noncomputable def id_r0 : E := (.sub (.add (.mul (.at NttA 0 0) (.at atA 0 0)) (.mul (.mul (.sub (.var 0) (.var 1)) (.sub (.var 0) (.var 1))) (.add (.mul (.at NtpA 0 0) (.at apA 0 0)) (.mul (.at NtsA 0 0) (.at asA 0 0))))) (.mul (.at XA 0 0) (.at rtA 0 0)))
kcheck sz_r0 : id_r0.sz 9 17 4
kcheck pc_r0 : id_r0.pc
kcheck ck_r0_00 : id_r0.zl 9 17 (0, false) (0, false) (bls 4)
kcheck ck_r0_01 : id_r0.zl 9 17 (0, false) (1, false) (bls 4)
kcheck ck_r0_02 : id_r0.zl 9 17 (0, false) (1, true) (bls 4)
kcheck ck_r0_03 : id_r0.zl 9 17 (0, false) (2, false) (bls 4)
kcheck ck_r0_04 : id_r0.zl 9 17 (0, false) (2, true) (bls 4)
theorem row_r0_0 : id_r0.Row 9 17 4 0 := ⟨ck_r0_00, ck_r0_01, ck_r0_02, ck_r0_03, ck_r0_04⟩
kcheck ck_r0_10 : id_r0.zl 9 17 (1, false) (0, false) (bls 4)
kcheck ck_r0_11 : id_r0.zl 9 17 (1, false) (1, false) (bls 4)
kcheck ck_r0_12 : id_r0.zl 9 17 (1, false) (1, true) (bls 4)
kcheck ck_r0_13 : id_r0.zl 9 17 (1, false) (2, false) (bls 4)
kcheck ck_r0_14 : id_r0.zl 9 17 (1, false) (2, true) (bls 4)
theorem row_r0_1 : id_r0.Row 9 17 4 1 := ⟨ck_r0_10, ck_r0_11, ck_r0_12, ck_r0_13, ck_r0_14⟩
kcheck ck_r0_20 : id_r0.zl 9 17 (2, false) (0, false) (bls 4)
kcheck ck_r0_21 : id_r0.zl 9 17 (2, false) (1, false) (bls 4)
kcheck ck_r0_22 : id_r0.zl 9 17 (2, false) (1, true) (bls 4)
kcheck ck_r0_23 : id_r0.zl 9 17 (2, false) (2, false) (bls 4)
kcheck ck_r0_24 : id_r0.zl 9 17 (2, false) (2, true) (bls 4)
theorem row_r0_2 : id_r0.Row 9 17 4 2 := ⟨ck_r0_20, ck_r0_21, ck_r0_22, ck_r0_23, ck_r0_24⟩
kcheck ck_r0_30 : id_r0.zl 9 17 (3, false) (0, false) (bls 4)
kcheck ck_r0_31 : id_r0.zl 9 17 (3, false) (1, false) (bls 4)
kcheck ck_r0_32 : id_r0.zl 9 17 (3, false) (1, true) (bls 4)
kcheck ck_r0_33 : id_r0.zl 9 17 (3, false) (2, false) (bls 4)
kcheck ck_r0_34 : id_r0.zl 9 17 (3, false) (2, true) (bls 4)
theorem row_r0_3 : id_r0.Row 9 17 4 3 := ⟨ck_r0_30, ck_r0_31, ck_r0_32, ck_r0_33, ck_r0_34⟩
kcheck ck_r0_40 : id_r0.zl 9 17 (4, false) (0, false) (bls 4)
kcheck ck_r0_41 : id_r0.zl 9 17 (4, false) (1, false) (bls 4)
kcheck ck_r0_42 : id_r0.zl 9 17 (4, false) (1, true) (bls 4)
kcheck ck_r0_43 : id_r0.zl 9 17 (4, false) (2, false) (bls 4)
kcheck ck_r0_44 : id_r0.zl 9 17 (4, false) (2, true) (bls 4)
theorem row_r0_4 : id_r0.Row 9 17 4 4 := ⟨ck_r0_40, ck_r0_41, ck_r0_42, ck_r0_43, ck_r0_44⟩
theorem z_r0 {R : Type*} [CommRing R] (x : Fin 7 → R) : id_r0.ev x = 0 :=
  E.done (by norm_num) sz_r0 pc_r0 row_r0_0 row_r0_1 row_r0_2 row_r0_3 row_r0_4 x
end Ring5
