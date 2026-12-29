import Ring.Chk
import Ring.PolysA
import Ring.PolysB
set_option Elab.async false
namespace Ring5
/-- identity `r2` -/
noncomputable def id_r2 : E := (.sub (.add (.add (.mul (.at NtsA 0 0) (.at atA 0 0)) (.mul (.at NpsA 0 0) (.at apA 0 0))) (.mul (.at NssA 0 0) (.at asA 0 0))) (.mul (.at XA 0 0) (.at rsA 0 0)))
kcheck sz_r2 : id_r2.sz 7 16 2
kcheck pc_r2 : id_r2.pc
kcheck ck_r2_00 : id_r2.zl 7 16 (0, false) (0, false) (bls 2)
kcheck ck_r2_01 : id_r2.zl 7 16 (0, false) (1, false) (bls 2)
kcheck ck_r2_02 : id_r2.zl 7 16 (0, false) (1, true) (bls 2)
kcheck ck_r2_03 : id_r2.zl 7 16 (0, false) (2, false) (bls 2)
kcheck ck_r2_04 : id_r2.zl 7 16 (0, false) (2, true) (bls 2)
theorem row_r2_0 : id_r2.Row 7 16 2 0 := ⟨ck_r2_00, ck_r2_01, ck_r2_02, ck_r2_03, ck_r2_04⟩
kcheck ck_r2_10 : id_r2.zl 7 16 (1, false) (0, false) (bls 2)
kcheck ck_r2_11 : id_r2.zl 7 16 (1, false) (1, false) (bls 2)
kcheck ck_r2_12 : id_r2.zl 7 16 (1, false) (1, true) (bls 2)
kcheck ck_r2_13 : id_r2.zl 7 16 (1, false) (2, false) (bls 2)
kcheck ck_r2_14 : id_r2.zl 7 16 (1, false) (2, true) (bls 2)
theorem row_r2_1 : id_r2.Row 7 16 2 1 := ⟨ck_r2_10, ck_r2_11, ck_r2_12, ck_r2_13, ck_r2_14⟩
kcheck ck_r2_20 : id_r2.zl 7 16 (2, false) (0, false) (bls 2)
kcheck ck_r2_21 : id_r2.zl 7 16 (2, false) (1, false) (bls 2)
kcheck ck_r2_22 : id_r2.zl 7 16 (2, false) (1, true) (bls 2)
kcheck ck_r2_23 : id_r2.zl 7 16 (2, false) (2, false) (bls 2)
kcheck ck_r2_24 : id_r2.zl 7 16 (2, false) (2, true) (bls 2)
theorem row_r2_2 : id_r2.Row 7 16 2 2 := ⟨ck_r2_20, ck_r2_21, ck_r2_22, ck_r2_23, ck_r2_24⟩
kcheck ck_r2_30 : id_r2.zl 7 16 (3, false) (0, false) (bls 2)
kcheck ck_r2_31 : id_r2.zl 7 16 (3, false) (1, false) (bls 2)
kcheck ck_r2_32 : id_r2.zl 7 16 (3, false) (1, true) (bls 2)
kcheck ck_r2_33 : id_r2.zl 7 16 (3, false) (2, false) (bls 2)
kcheck ck_r2_34 : id_r2.zl 7 16 (3, false) (2, true) (bls 2)
theorem row_r2_3 : id_r2.Row 7 16 2 3 := ⟨ck_r2_30, ck_r2_31, ck_r2_32, ck_r2_33, ck_r2_34⟩
kcheck ck_r2_40 : id_r2.zl 7 16 (4, false) (0, false) (bls 2)
kcheck ck_r2_41 : id_r2.zl 7 16 (4, false) (1, false) (bls 2)
kcheck ck_r2_42 : id_r2.zl 7 16 (4, false) (1, true) (bls 2)
kcheck ck_r2_43 : id_r2.zl 7 16 (4, false) (2, false) (bls 2)
kcheck ck_r2_44 : id_r2.zl 7 16 (4, false) (2, true) (bls 2)
theorem row_r2_4 : id_r2.Row 7 16 2 4 := ⟨ck_r2_40, ck_r2_41, ck_r2_42, ck_r2_43, ck_r2_44⟩
theorem z_r2 {R : Type*} [CommRing R] (x : Fin 7 → R) : id_r2.ev x = 0 :=
  E.done (by norm_num) sz_r2 pc_r2 row_r2_0 row_r2_1 row_r2_2 row_r2_3 row_r2_4 x
end Ring5
