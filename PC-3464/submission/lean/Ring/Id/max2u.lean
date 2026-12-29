import Ring.Chk
import Ring.PolysA
import Ring.PolysB
set_option Elab.async false
namespace Ring5
/-- identity `max2u` -/
noncomputable def id_max2u : E := (.sub (.mul (.mul (.add (.add (.mul (.var 0) (.var 0)) (.mul (.sub (.var 2) (.con (2))) (.var 0))) (.con (1))) (.add (.sub (.mul (.mul (.var 3) (.var 3)) (.mul (.var 0) (.var 0))) (.mul (.sub (.add (.con (1)) (.mul (.var 3) (.var 3))) (.mul (.mul (.var 3) (.var 3)) (.var 2))) (.var 0))) (.con (1)))) (.add (.sub (.sub (.mul (.at XA 0 0) (.at bsA 1 0)) (.mul (.at bsA 0 0) (.at XA 1 0))) (.mul (.at atA 0 0) (.at apA 1 0))) (.mul (.at apA 0 0) (.at atA 1 0)))) (.sub (.add (.add (.mul (.at NtsA 0 0) (.at atA 0 1)) (.mul (.at NpsA 0 0) (.at apA 0 1))) (.mul (.at NssA 0 0) (.at asA 0 1))) (.mul (.at rsA 0 0) (.at XA 0 1))))
kcheck sz_max2u : id_max2u.sz 6 16 2
kcheck pc_max2u : id_max2u.pc
kcheck ck_max2u_00 : id_max2u.zl 6 16 (0, false) (0, false) (bls 2)
kcheck ck_max2u_01 : id_max2u.zl 6 16 (0, false) (1, false) (bls 2)
kcheck ck_max2u_02 : id_max2u.zl 6 16 (0, false) (1, true) (bls 2)
kcheck ck_max2u_03 : id_max2u.zl 6 16 (0, false) (2, false) (bls 2)
kcheck ck_max2u_04 : id_max2u.zl 6 16 (0, false) (2, true) (bls 2)
theorem row_max2u_0 : id_max2u.Row 6 16 2 0 := ⟨ck_max2u_00, ck_max2u_01, ck_max2u_02, ck_max2u_03, ck_max2u_04⟩
kcheck ck_max2u_10 : id_max2u.zl 6 16 (1, false) (0, false) (bls 2)
kcheck ck_max2u_11 : id_max2u.zl 6 16 (1, false) (1, false) (bls 2)
kcheck ck_max2u_12 : id_max2u.zl 6 16 (1, false) (1, true) (bls 2)
kcheck ck_max2u_13 : id_max2u.zl 6 16 (1, false) (2, false) (bls 2)
kcheck ck_max2u_14 : id_max2u.zl 6 16 (1, false) (2, true) (bls 2)
theorem row_max2u_1 : id_max2u.Row 6 16 2 1 := ⟨ck_max2u_10, ck_max2u_11, ck_max2u_12, ck_max2u_13, ck_max2u_14⟩
kcheck ck_max2u_20 : id_max2u.zl 6 16 (2, false) (0, false) (bls 2)
kcheck ck_max2u_21 : id_max2u.zl 6 16 (2, false) (1, false) (bls 2)
kcheck ck_max2u_22 : id_max2u.zl 6 16 (2, false) (1, true) (bls 2)
kcheck ck_max2u_23 : id_max2u.zl 6 16 (2, false) (2, false) (bls 2)
kcheck ck_max2u_24 : id_max2u.zl 6 16 (2, false) (2, true) (bls 2)
theorem row_max2u_2 : id_max2u.Row 6 16 2 2 := ⟨ck_max2u_20, ck_max2u_21, ck_max2u_22, ck_max2u_23, ck_max2u_24⟩
kcheck ck_max2u_30 : id_max2u.zl 6 16 (3, false) (0, false) (bls 2)
kcheck ck_max2u_31 : id_max2u.zl 6 16 (3, false) (1, false) (bls 2)
kcheck ck_max2u_32 : id_max2u.zl 6 16 (3, false) (1, true) (bls 2)
kcheck ck_max2u_33 : id_max2u.zl 6 16 (3, false) (2, false) (bls 2)
kcheck ck_max2u_34 : id_max2u.zl 6 16 (3, false) (2, true) (bls 2)
theorem row_max2u_3 : id_max2u.Row 6 16 2 3 := ⟨ck_max2u_30, ck_max2u_31, ck_max2u_32, ck_max2u_33, ck_max2u_34⟩
kcheck ck_max2u_40 : id_max2u.zl 6 16 (4, false) (0, false) (bls 2)
kcheck ck_max2u_41 : id_max2u.zl 6 16 (4, false) (1, false) (bls 2)
kcheck ck_max2u_42 : id_max2u.zl 6 16 (4, false) (1, true) (bls 2)
kcheck ck_max2u_43 : id_max2u.zl 6 16 (4, false) (2, false) (bls 2)
kcheck ck_max2u_44 : id_max2u.zl 6 16 (4, false) (2, true) (bls 2)
theorem row_max2u_4 : id_max2u.Row 6 16 2 4 := ⟨ck_max2u_40, ck_max2u_41, ck_max2u_42, ck_max2u_43, ck_max2u_44⟩
theorem z_max2u {R : Type*} [CommRing R] (x : Fin 7 → R) : id_max2u.ev x = 0 :=
  E.done (by norm_num) sz_max2u pc_max2u row_max2u_0 row_max2u_1 row_max2u_2 row_max2u_3 row_max2u_4 x
end Ring5
