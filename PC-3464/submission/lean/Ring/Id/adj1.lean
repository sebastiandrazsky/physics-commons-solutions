import Ring.Chk
import Ring.PolysA
import Ring.PolysB
set_option Elab.async false
namespace Ring5
/-- identity `adj1` -/
noncomputable def id_adj1 : E := (.sub (.sub (.mul (.at NpsA 0 0) (.at NtsA 0 0)) (.mul (.at NtpA 0 0) (.at NssA 0 0))) (.mul (.mul (.mul (.add (.add (.mul (.var 0) (.var 0)) (.mul (.sub (.var 2) (.con (2))) (.var 0))) (.con (1))) (.add (.sub (.mul (.mul (.var 3) (.var 3)) (.mul (.var 0) (.var 0))) (.mul (.sub (.add (.con (1)) (.mul (.var 3) (.var 3))) (.mul (.mul (.var 3) (.var 3)) (.var 2))) (.var 0))) (.con (1)))) (.mul (.add (.add (.mul (.var 1) (.var 1)) (.mul (.sub (.var 2) (.con (2))) (.var 1))) (.con (1))) (.add (.sub (.mul (.mul (.var 3) (.var 3)) (.mul (.var 1) (.var 1))) (.mul (.sub (.add (.con (1)) (.mul (.var 3) (.var 3))) (.mul (.mul (.var 3) (.var 3)) (.var 2))) (.var 1))) (.con (1))))) (.sub (.mul (.at XA 0 0) (.at GtpA 0 0)) (.mul (.at atA 0 0) (.at apA 0 0)))))
kcheck sz_adj1 : id_adj1.sz 9 18 2
kcheck pc_adj1 : id_adj1.pc
kcheck ck_adj1_00 : id_adj1.zl 9 18 (0, false) (0, false) (bls 2)
kcheck ck_adj1_01 : id_adj1.zl 9 18 (0, false) (1, false) (bls 2)
kcheck ck_adj1_02 : id_adj1.zl 9 18 (0, false) (1, true) (bls 2)
kcheck ck_adj1_03 : id_adj1.zl 9 18 (0, false) (2, false) (bls 2)
kcheck ck_adj1_04 : id_adj1.zl 9 18 (0, false) (2, true) (bls 2)
theorem row_adj1_0 : id_adj1.Row 9 18 2 0 := ⟨ck_adj1_00, ck_adj1_01, ck_adj1_02, ck_adj1_03, ck_adj1_04⟩
kcheck ck_adj1_10 : id_adj1.zl 9 18 (1, false) (0, false) (bls 2)
kcheck ck_adj1_11 : id_adj1.zl 9 18 (1, false) (1, false) (bls 2)
kcheck ck_adj1_12 : id_adj1.zl 9 18 (1, false) (1, true) (bls 2)
kcheck ck_adj1_13 : id_adj1.zl 9 18 (1, false) (2, false) (bls 2)
kcheck ck_adj1_14 : id_adj1.zl 9 18 (1, false) (2, true) (bls 2)
theorem row_adj1_1 : id_adj1.Row 9 18 2 1 := ⟨ck_adj1_10, ck_adj1_11, ck_adj1_12, ck_adj1_13, ck_adj1_14⟩
kcheck ck_adj1_20 : id_adj1.zl 9 18 (2, false) (0, false) (bls 2)
kcheck ck_adj1_21 : id_adj1.zl 9 18 (2, false) (1, false) (bls 2)
kcheck ck_adj1_22 : id_adj1.zl 9 18 (2, false) (1, true) (bls 2)
kcheck ck_adj1_23 : id_adj1.zl 9 18 (2, false) (2, false) (bls 2)
kcheck ck_adj1_24 : id_adj1.zl 9 18 (2, false) (2, true) (bls 2)
theorem row_adj1_2 : id_adj1.Row 9 18 2 2 := ⟨ck_adj1_20, ck_adj1_21, ck_adj1_22, ck_adj1_23, ck_adj1_24⟩
kcheck ck_adj1_30 : id_adj1.zl 9 18 (3, false) (0, false) (bls 2)
kcheck ck_adj1_31 : id_adj1.zl 9 18 (3, false) (1, false) (bls 2)
kcheck ck_adj1_32 : id_adj1.zl 9 18 (3, false) (1, true) (bls 2)
kcheck ck_adj1_33 : id_adj1.zl 9 18 (3, false) (2, false) (bls 2)
kcheck ck_adj1_34 : id_adj1.zl 9 18 (3, false) (2, true) (bls 2)
theorem row_adj1_3 : id_adj1.Row 9 18 2 3 := ⟨ck_adj1_30, ck_adj1_31, ck_adj1_32, ck_adj1_33, ck_adj1_34⟩
kcheck ck_adj1_40 : id_adj1.zl 9 18 (4, false) (0, false) (bls 2)
kcheck ck_adj1_41 : id_adj1.zl 9 18 (4, false) (1, false) (bls 2)
kcheck ck_adj1_42 : id_adj1.zl 9 18 (4, false) (1, true) (bls 2)
kcheck ck_adj1_43 : id_adj1.zl 9 18 (4, false) (2, false) (bls 2)
kcheck ck_adj1_44 : id_adj1.zl 9 18 (4, false) (2, true) (bls 2)
theorem row_adj1_4 : id_adj1.Row 9 18 2 4 := ⟨ck_adj1_40, ck_adj1_41, ck_adj1_42, ck_adj1_43, ck_adj1_44⟩
theorem z_adj1 {R : Type*} [CommRing R] (x : Fin 7 → R) : id_adj1.ev x = 0 :=
  E.done (by norm_num) sz_adj1 pc_adj1 row_adj1_0 row_adj1_1 row_adj1_2 row_adj1_3 row_adj1_4 x
end Ring5
