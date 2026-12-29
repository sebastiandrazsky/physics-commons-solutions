import Ring.Chk
import Ring.PolysA
import Ring.PolysB
set_option Elab.async false
namespace Ring5
/-- identity `r1` -/
noncomputable def id_r1 : E := (.sub (.add (.add (.mul (.at NtpA 0 0) (.at atA 0 0)) (.mul (.at NppA 0 0) (.at apA 0 0))) (.mul (.at NpsA 0 0) (.at asA 0 0))) (.mul (.at XA 0 0) (.at rpA 0 0)))
kcheck sz_r1 : id_r1.sz 7 16 2
kcheck pc_r1 : id_r1.pc
kcheck ck_r1_00 : id_r1.zl 7 16 (0, false) (0, false) (bls 2)
kcheck ck_r1_01 : id_r1.zl 7 16 (0, false) (1, false) (bls 2)
kcheck ck_r1_02 : id_r1.zl 7 16 (0, false) (1, true) (bls 2)
kcheck ck_r1_03 : id_r1.zl 7 16 (0, false) (2, false) (bls 2)
kcheck ck_r1_04 : id_r1.zl 7 16 (0, false) (2, true) (bls 2)
theorem row_r1_0 : id_r1.Row 7 16 2 0 := ⟨ck_r1_00, ck_r1_01, ck_r1_02, ck_r1_03, ck_r1_04⟩
kcheck ck_r1_10 : id_r1.zl 7 16 (1, false) (0, false) (bls 2)
kcheck ck_r1_11 : id_r1.zl 7 16 (1, false) (1, false) (bls 2)
kcheck ck_r1_12 : id_r1.zl 7 16 (1, false) (1, true) (bls 2)
kcheck ck_r1_13 : id_r1.zl 7 16 (1, false) (2, false) (bls 2)
kcheck ck_r1_14 : id_r1.zl 7 16 (1, false) (2, true) (bls 2)
theorem row_r1_1 : id_r1.Row 7 16 2 1 := ⟨ck_r1_10, ck_r1_11, ck_r1_12, ck_r1_13, ck_r1_14⟩
kcheck ck_r1_20 : id_r1.zl 7 16 (2, false) (0, false) (bls 2)
kcheck ck_r1_21 : id_r1.zl 7 16 (2, false) (1, false) (bls 2)
kcheck ck_r1_22 : id_r1.zl 7 16 (2, false) (1, true) (bls 2)
kcheck ck_r1_23 : id_r1.zl 7 16 (2, false) (2, false) (bls 2)
kcheck ck_r1_24 : id_r1.zl 7 16 (2, false) (2, true) (bls 2)
theorem row_r1_2 : id_r1.Row 7 16 2 2 := ⟨ck_r1_20, ck_r1_21, ck_r1_22, ck_r1_23, ck_r1_24⟩
kcheck ck_r1_30 : id_r1.zl 7 16 (3, false) (0, false) (bls 2)
kcheck ck_r1_31 : id_r1.zl 7 16 (3, false) (1, false) (bls 2)
kcheck ck_r1_32 : id_r1.zl 7 16 (3, false) (1, true) (bls 2)
kcheck ck_r1_33 : id_r1.zl 7 16 (3, false) (2, false) (bls 2)
kcheck ck_r1_34 : id_r1.zl 7 16 (3, false) (2, true) (bls 2)
theorem row_r1_3 : id_r1.Row 7 16 2 3 := ⟨ck_r1_30, ck_r1_31, ck_r1_32, ck_r1_33, ck_r1_34⟩
kcheck ck_r1_40 : id_r1.zl 7 16 (4, false) (0, false) (bls 2)
kcheck ck_r1_41 : id_r1.zl 7 16 (4, false) (1, false) (bls 2)
kcheck ck_r1_42 : id_r1.zl 7 16 (4, false) (1, true) (bls 2)
kcheck ck_r1_43 : id_r1.zl 7 16 (4, false) (2, false) (bls 2)
kcheck ck_r1_44 : id_r1.zl 7 16 (4, false) (2, true) (bls 2)
theorem row_r1_4 : id_r1.Row 7 16 2 4 := ⟨ck_r1_40, ck_r1_41, ck_r1_42, ck_r1_43, ck_r1_44⟩
theorem z_r1 {R : Type*} [CommRing R] (x : Fin 7 → R) : id_r1.ev x = 0 :=
  E.done (by norm_num) sz_r1 pc_r1 row_r1_0 row_r1_1 row_r1_2 row_r1_3 row_r1_4 x
end Ring5
