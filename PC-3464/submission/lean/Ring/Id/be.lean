import Ring.Chk
import Ring.PolysA
import Ring.PolysB
set_option Elab.async false
namespace Ring5
/-- identity `be` -/
noncomputable def id_be : E := (.sub (.add (.mul (.at atA 0 0) (.at btA 0 0)) (.mul (.sub (.var 0) (.var 1)) (.add (.mul (.at apA 0 0) (.at bpA 0 0)) (.mul (.at asA 0 0) (.at bsA 0 0))))) (.mul (.at XA 0 0) (.at beA 0 0)))
kcheck sz_be : id_be.sz 6 15 3
kcheck pc_be : id_be.pc
kcheck ck_be_00 : id_be.zl 6 15 (0, false) (0, false) (bls 3)
kcheck ck_be_01 : id_be.zl 6 15 (0, false) (1, false) (bls 3)
kcheck ck_be_02 : id_be.zl 6 15 (0, false) (1, true) (bls 3)
kcheck ck_be_03 : id_be.zl 6 15 (0, false) (2, false) (bls 3)
kcheck ck_be_04 : id_be.zl 6 15 (0, false) (2, true) (bls 3)
theorem row_be_0 : id_be.Row 6 15 3 0 := ⟨ck_be_00, ck_be_01, ck_be_02, ck_be_03, ck_be_04⟩
kcheck ck_be_10 : id_be.zl 6 15 (1, false) (0, false) (bls 3)
kcheck ck_be_11 : id_be.zl 6 15 (1, false) (1, false) (bls 3)
kcheck ck_be_12 : id_be.zl 6 15 (1, false) (1, true) (bls 3)
kcheck ck_be_13 : id_be.zl 6 15 (1, false) (2, false) (bls 3)
kcheck ck_be_14 : id_be.zl 6 15 (1, false) (2, true) (bls 3)
theorem row_be_1 : id_be.Row 6 15 3 1 := ⟨ck_be_10, ck_be_11, ck_be_12, ck_be_13, ck_be_14⟩
kcheck ck_be_20 : id_be.zl 6 15 (2, false) (0, false) (bls 3)
kcheck ck_be_21 : id_be.zl 6 15 (2, false) (1, false) (bls 3)
kcheck ck_be_22 : id_be.zl 6 15 (2, false) (1, true) (bls 3)
kcheck ck_be_23 : id_be.zl 6 15 (2, false) (2, false) (bls 3)
kcheck ck_be_24 : id_be.zl 6 15 (2, false) (2, true) (bls 3)
theorem row_be_2 : id_be.Row 6 15 3 2 := ⟨ck_be_20, ck_be_21, ck_be_22, ck_be_23, ck_be_24⟩
kcheck ck_be_30 : id_be.zl 6 15 (3, false) (0, false) (bls 3)
kcheck ck_be_31 : id_be.zl 6 15 (3, false) (1, false) (bls 3)
kcheck ck_be_32 : id_be.zl 6 15 (3, false) (1, true) (bls 3)
kcheck ck_be_33 : id_be.zl 6 15 (3, false) (2, false) (bls 3)
kcheck ck_be_34 : id_be.zl 6 15 (3, false) (2, true) (bls 3)
theorem row_be_3 : id_be.Row 6 15 3 3 := ⟨ck_be_30, ck_be_31, ck_be_32, ck_be_33, ck_be_34⟩
kcheck ck_be_40 : id_be.zl 6 15 (4, false) (0, false) (bls 3)
kcheck ck_be_41 : id_be.zl 6 15 (4, false) (1, false) (bls 3)
kcheck ck_be_42 : id_be.zl 6 15 (4, false) (1, true) (bls 3)
kcheck ck_be_43 : id_be.zl 6 15 (4, false) (2, false) (bls 3)
kcheck ck_be_44 : id_be.zl 6 15 (4, false) (2, true) (bls 3)
theorem row_be_4 : id_be.Row 6 15 3 4 := ⟨ck_be_40, ck_be_41, ck_be_42, ck_be_43, ck_be_44⟩
theorem z_be {R : Type*} [CommRing R] (x : Fin 7 → R) : id_be.ev x = 0 :=
  E.done (by norm_num) sz_be pc_be row_be_0 row_be_1 row_be_2 row_be_3 row_be_4 x
end Ring5
