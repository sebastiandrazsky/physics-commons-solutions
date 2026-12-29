import Ring.Chk
import Ring.PolysA
import Ring.PolysB
set_option Elab.async false
namespace Ring5
/-- identity `pt` -/
noncomputable def id_pt : E := (.sub (.add (.mul (.at atA 0 0) (.at rtA 0 0)) (.mul (.mul (.sub (.var 0) (.var 1)) (.sub (.var 0) (.var 1))) (.add (.mul (.at apA 0 0) (.at rpA 0 0)) (.mul (.at asA 0 0) (.at rsA 0 0))))) (.mul (.at XA 0 0) (.at ptA 0 0)))
kcheck sz_pt : id_pt.sz 9 17 3
kcheck pc_pt : id_pt.pc
kcheck ck_pt_00 : id_pt.zl 9 17 (0, false) (0, false) (bls 3)
kcheck ck_pt_01 : id_pt.zl 9 17 (0, false) (1, false) (bls 3)
kcheck ck_pt_02 : id_pt.zl 9 17 (0, false) (1, true) (bls 3)
kcheck ck_pt_03 : id_pt.zl 9 17 (0, false) (2, false) (bls 3)
kcheck ck_pt_04 : id_pt.zl 9 17 (0, false) (2, true) (bls 3)
theorem row_pt_0 : id_pt.Row 9 17 3 0 := ⟨ck_pt_00, ck_pt_01, ck_pt_02, ck_pt_03, ck_pt_04⟩
kcheck ck_pt_10 : id_pt.zl 9 17 (1, false) (0, false) (bls 3)
kcheck ck_pt_11 : id_pt.zl 9 17 (1, false) (1, false) (bls 3)
kcheck ck_pt_12 : id_pt.zl 9 17 (1, false) (1, true) (bls 3)
kcheck ck_pt_13 : id_pt.zl 9 17 (1, false) (2, false) (bls 3)
kcheck ck_pt_14 : id_pt.zl 9 17 (1, false) (2, true) (bls 3)
theorem row_pt_1 : id_pt.Row 9 17 3 1 := ⟨ck_pt_10, ck_pt_11, ck_pt_12, ck_pt_13, ck_pt_14⟩
kcheck ck_pt_20 : id_pt.zl 9 17 (2, false) (0, false) (bls 3)
kcheck ck_pt_21 : id_pt.zl 9 17 (2, false) (1, false) (bls 3)
kcheck ck_pt_22 : id_pt.zl 9 17 (2, false) (1, true) (bls 3)
kcheck ck_pt_23 : id_pt.zl 9 17 (2, false) (2, false) (bls 3)
kcheck ck_pt_24 : id_pt.zl 9 17 (2, false) (2, true) (bls 3)
theorem row_pt_2 : id_pt.Row 9 17 3 2 := ⟨ck_pt_20, ck_pt_21, ck_pt_22, ck_pt_23, ck_pt_24⟩
kcheck ck_pt_30 : id_pt.zl 9 17 (3, false) (0, false) (bls 3)
kcheck ck_pt_31 : id_pt.zl 9 17 (3, false) (1, false) (bls 3)
kcheck ck_pt_32 : id_pt.zl 9 17 (3, false) (1, true) (bls 3)
kcheck ck_pt_33 : id_pt.zl 9 17 (3, false) (2, false) (bls 3)
kcheck ck_pt_34 : id_pt.zl 9 17 (3, false) (2, true) (bls 3)
theorem row_pt_3 : id_pt.Row 9 17 3 3 := ⟨ck_pt_30, ck_pt_31, ck_pt_32, ck_pt_33, ck_pt_34⟩
kcheck ck_pt_40 : id_pt.zl 9 17 (4, false) (0, false) (bls 3)
kcheck ck_pt_41 : id_pt.zl 9 17 (4, false) (1, false) (bls 3)
kcheck ck_pt_42 : id_pt.zl 9 17 (4, false) (1, true) (bls 3)
kcheck ck_pt_43 : id_pt.zl 9 17 (4, false) (2, false) (bls 3)
kcheck ck_pt_44 : id_pt.zl 9 17 (4, false) (2, true) (bls 3)
theorem row_pt_4 : id_pt.Row 9 17 3 4 := ⟨ck_pt_40, ck_pt_41, ck_pt_42, ck_pt_43, ck_pt_44⟩
theorem z_pt {R : Type*} [CommRing R] (x : Fin 7 → R) : id_pt.ev x = 0 :=
  E.done (by norm_num) sz_pt pc_pt row_pt_0 row_pt_1 row_pt_2 row_pt_3 row_pt_4 x
end Ring5
