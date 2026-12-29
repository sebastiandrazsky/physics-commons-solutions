import Ring.Chk
import Ring.PolysA
import Ring.PolysB
set_option Elab.async false
namespace Ring5
/-- identity `adj0` -/
noncomputable def id_adj0 : E := (.sub (.sub (.mul (.at NppA 0 0) (.at NssA 0 0)) (.mul (.at NpsA 0 0) (.at NpsA 0 0))) (.mul (.mul (.mul (.add (.add (.mul (.var 0) (.var 0)) (.mul (.sub (.var 2) (.con (2))) (.var 0))) (.con (1))) (.add (.sub (.mul (.mul (.var 3) (.var 3)) (.mul (.var 0) (.var 0))) (.mul (.sub (.add (.con (1)) (.mul (.var 3) (.var 3))) (.mul (.mul (.var 3) (.var 3)) (.var 2))) (.var 0))) (.con (1)))) (.mul (.add (.add (.mul (.var 1) (.var 1)) (.mul (.sub (.var 2) (.con (2))) (.var 1))) (.con (1))) (.add (.sub (.mul (.mul (.var 3) (.var 3)) (.mul (.var 1) (.var 1))) (.mul (.sub (.add (.con (1)) (.mul (.var 3) (.var 3))) (.mul (.mul (.var 3) (.var 3)) (.var 2))) (.var 1))) (.con (1))))) (.sub (.mul (.at XA 0 0) (.at GttA 0 0)) (.mul (.at atA 0 0) (.at atA 0 0)))))
kcheck sz_adj0 : id_adj0.sz 9 17 1
kcheck pc_adj0 : id_adj0.pc
kcheck ck_adj0_00 : id_adj0.zl 9 17 (0, false) (0, false) (bls 1)
kcheck ck_adj0_01 : id_adj0.zl 9 17 (0, false) (1, false) (bls 1)
kcheck ck_adj0_02 : id_adj0.zl 9 17 (0, false) (1, true) (bls 1)
kcheck ck_adj0_03 : id_adj0.zl 9 17 (0, false) (2, false) (bls 1)
kcheck ck_adj0_04 : id_adj0.zl 9 17 (0, false) (2, true) (bls 1)
theorem row_adj0_0 : id_adj0.Row 9 17 1 0 := ⟨ck_adj0_00, ck_adj0_01, ck_adj0_02, ck_adj0_03, ck_adj0_04⟩
kcheck ck_adj0_10 : id_adj0.zl 9 17 (1, false) (0, false) (bls 1)
kcheck ck_adj0_11 : id_adj0.zl 9 17 (1, false) (1, false) (bls 1)
kcheck ck_adj0_12 : id_adj0.zl 9 17 (1, false) (1, true) (bls 1)
kcheck ck_adj0_13 : id_adj0.zl 9 17 (1, false) (2, false) (bls 1)
kcheck ck_adj0_14 : id_adj0.zl 9 17 (1, false) (2, true) (bls 1)
theorem row_adj0_1 : id_adj0.Row 9 17 1 1 := ⟨ck_adj0_10, ck_adj0_11, ck_adj0_12, ck_adj0_13, ck_adj0_14⟩
kcheck ck_adj0_20 : id_adj0.zl 9 17 (2, false) (0, false) (bls 1)
kcheck ck_adj0_21 : id_adj0.zl 9 17 (2, false) (1, false) (bls 1)
kcheck ck_adj0_22 : id_adj0.zl 9 17 (2, false) (1, true) (bls 1)
kcheck ck_adj0_23 : id_adj0.zl 9 17 (2, false) (2, false) (bls 1)
kcheck ck_adj0_24 : id_adj0.zl 9 17 (2, false) (2, true) (bls 1)
theorem row_adj0_2 : id_adj0.Row 9 17 1 2 := ⟨ck_adj0_20, ck_adj0_21, ck_adj0_22, ck_adj0_23, ck_adj0_24⟩
kcheck ck_adj0_30 : id_adj0.zl 9 17 (3, false) (0, false) (bls 1)
kcheck ck_adj0_31 : id_adj0.zl 9 17 (3, false) (1, false) (bls 1)
kcheck ck_adj0_32 : id_adj0.zl 9 17 (3, false) (1, true) (bls 1)
kcheck ck_adj0_33 : id_adj0.zl 9 17 (3, false) (2, false) (bls 1)
kcheck ck_adj0_34 : id_adj0.zl 9 17 (3, false) (2, true) (bls 1)
theorem row_adj0_3 : id_adj0.Row 9 17 1 3 := ⟨ck_adj0_30, ck_adj0_31, ck_adj0_32, ck_adj0_33, ck_adj0_34⟩
kcheck ck_adj0_40 : id_adj0.zl 9 17 (4, false) (0, false) (bls 1)
kcheck ck_adj0_41 : id_adj0.zl 9 17 (4, false) (1, false) (bls 1)
kcheck ck_adj0_42 : id_adj0.zl 9 17 (4, false) (1, true) (bls 1)
kcheck ck_adj0_43 : id_adj0.zl 9 17 (4, false) (2, false) (bls 1)
kcheck ck_adj0_44 : id_adj0.zl 9 17 (4, false) (2, true) (bls 1)
theorem row_adj0_4 : id_adj0.Row 9 17 1 4 := ⟨ck_adj0_40, ck_adj0_41, ck_adj0_42, ck_adj0_43, ck_adj0_44⟩
theorem z_adj0 {R : Type*} [CommRing R] (x : Fin 7 → R) : id_adj0.ev x = 0 :=
  E.done (by norm_num) sz_adj0 pc_adj0 row_adj0_0 row_adj0_1 row_adj0_2 row_adj0_3 row_adj0_4 x
end Ring5
