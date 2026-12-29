import Ring.Chk
import Ring.PolysA
import Ring.PolysB
set_option Elab.async false
namespace Ring5
/-- identity `adj2` -/
noncomputable def id_adj2 : E := (.sub (.sub (.mul (.at NtpA 0 0) (.at NpsA 0 0)) (.mul (.at NtsA 0 0) (.at NppA 0 0))) (.mul (.mul (.mul (.add (.add (.mul (.var 0) (.var 0)) (.mul (.sub (.var 2) (.con (2))) (.var 0))) (.con (1))) (.add (.sub (.mul (.mul (.var 3) (.var 3)) (.mul (.var 0) (.var 0))) (.mul (.sub (.add (.con (1)) (.mul (.var 3) (.var 3))) (.mul (.mul (.var 3) (.var 3)) (.var 2))) (.var 0))) (.con (1)))) (.mul (.add (.add (.mul (.var 1) (.var 1)) (.mul (.sub (.var 2) (.con (2))) (.var 1))) (.con (1))) (.add (.sub (.mul (.mul (.var 3) (.var 3)) (.mul (.var 1) (.var 1))) (.mul (.sub (.add (.con (1)) (.mul (.var 3) (.var 3))) (.mul (.mul (.var 3) (.var 3)) (.var 2))) (.var 1))) (.con (1))))) (.sub (.mul (.at XA 0 0) (.at GtsA 0 0)) (.mul (.at atA 0 0) (.at asA 0 0)))))
kcheck sz_adj2 : id_adj2.sz 9 18 2
kcheck pc_adj2 : id_adj2.pc
kcheck ck_adj2_00 : id_adj2.zl 9 18 (0, false) (0, false) (bls 2)
kcheck ck_adj2_01 : id_adj2.zl 9 18 (0, false) (1, false) (bls 2)
kcheck ck_adj2_02 : id_adj2.zl 9 18 (0, false) (1, true) (bls 2)
kcheck ck_adj2_03 : id_adj2.zl 9 18 (0, false) (2, false) (bls 2)
kcheck ck_adj2_04 : id_adj2.zl 9 18 (0, false) (2, true) (bls 2)
theorem row_adj2_0 : id_adj2.Row 9 18 2 0 := ⟨ck_adj2_00, ck_adj2_01, ck_adj2_02, ck_adj2_03, ck_adj2_04⟩
kcheck ck_adj2_10 : id_adj2.zl 9 18 (1, false) (0, false) (bls 2)
kcheck ck_adj2_11 : id_adj2.zl 9 18 (1, false) (1, false) (bls 2)
kcheck ck_adj2_12 : id_adj2.zl 9 18 (1, false) (1, true) (bls 2)
kcheck ck_adj2_13 : id_adj2.zl 9 18 (1, false) (2, false) (bls 2)
kcheck ck_adj2_14 : id_adj2.zl 9 18 (1, false) (2, true) (bls 2)
theorem row_adj2_1 : id_adj2.Row 9 18 2 1 := ⟨ck_adj2_10, ck_adj2_11, ck_adj2_12, ck_adj2_13, ck_adj2_14⟩
kcheck ck_adj2_20 : id_adj2.zl 9 18 (2, false) (0, false) (bls 2)
kcheck ck_adj2_21 : id_adj2.zl 9 18 (2, false) (1, false) (bls 2)
kcheck ck_adj2_22 : id_adj2.zl 9 18 (2, false) (1, true) (bls 2)
kcheck ck_adj2_23 : id_adj2.zl 9 18 (2, false) (2, false) (bls 2)
kcheck ck_adj2_24 : id_adj2.zl 9 18 (2, false) (2, true) (bls 2)
theorem row_adj2_2 : id_adj2.Row 9 18 2 2 := ⟨ck_adj2_20, ck_adj2_21, ck_adj2_22, ck_adj2_23, ck_adj2_24⟩
kcheck ck_adj2_30 : id_adj2.zl 9 18 (3, false) (0, false) (bls 2)
kcheck ck_adj2_31 : id_adj2.zl 9 18 (3, false) (1, false) (bls 2)
kcheck ck_adj2_32 : id_adj2.zl 9 18 (3, false) (1, true) (bls 2)
kcheck ck_adj2_33 : id_adj2.zl 9 18 (3, false) (2, false) (bls 2)
kcheck ck_adj2_34 : id_adj2.zl 9 18 (3, false) (2, true) (bls 2)
theorem row_adj2_3 : id_adj2.Row 9 18 2 3 := ⟨ck_adj2_30, ck_adj2_31, ck_adj2_32, ck_adj2_33, ck_adj2_34⟩
kcheck ck_adj2_40 : id_adj2.zl 9 18 (4, false) (0, false) (bls 2)
kcheck ck_adj2_41 : id_adj2.zl 9 18 (4, false) (1, false) (bls 2)
kcheck ck_adj2_42 : id_adj2.zl 9 18 (4, false) (1, true) (bls 2)
kcheck ck_adj2_43 : id_adj2.zl 9 18 (4, false) (2, false) (bls 2)
kcheck ck_adj2_44 : id_adj2.zl 9 18 (4, false) (2, true) (bls 2)
theorem row_adj2_4 : id_adj2.Row 9 18 2 4 := ⟨ck_adj2_40, ck_adj2_41, ck_adj2_42, ck_adj2_43, ck_adj2_44⟩
theorem z_adj2 {R : Type*} [CommRing R] (x : Fin 7 → R) : id_adj2.ev x = 0 :=
  E.done (by norm_num) sz_adj2 pc_adj2 row_adj2_0 row_adj2_1 row_adj2_2 row_adj2_3 row_adj2_4 x
end Ring5
