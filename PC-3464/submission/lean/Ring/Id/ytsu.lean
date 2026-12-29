import Ring.Chk
import Ring.PolysA
import Ring.PolysB
set_option Elab.async false
namespace Ring5
/-- identity `ytsu` -/
noncomputable def id_ytsu : E := (.sub (.mul (.mul (.add (.add (.mul (.var 0) (.var 0)) (.mul (.sub (.var 2) (.con (2))) (.var 0))) (.con (1))) (.add (.sub (.mul (.mul (.var 3) (.var 3)) (.mul (.var 0) (.var 0))) (.mul (.sub (.add (.con (1)) (.mul (.var 3) (.var 3))) (.mul (.mul (.var 3) (.var 3)) (.var 2))) (.var 0))) (.con (1)))) (.sub (.sub (.mul (.at XA 0 0) (.at ytsA 1 0)) (.mul (.at ytsA 0 0) (.at XA 1 0))) (.sub (.mul (.at bsA 0 0) (.at atA 1 0)) (.mul (.at atA 0 0) (.at bsA 1 0))))) (.sub (.add (.add (.mul (.at GttA 0 0) (.at NtsA 0 1)) (.mul (.at GtpA 0 0) (.at NpsA 0 1))) (.mul (.at GtsA 0 0) (.at NssA 0 1))) (.mul (.at atA 0 0) (.at rsA 0 1))))
kcheck sz_ytsu : id_ytsu.sz 6 16 2
kcheck pc_ytsu : id_ytsu.pc
kcheck ck_ytsu_00 : id_ytsu.zl 6 16 (0, false) (0, false) (bls 2)
kcheck ck_ytsu_01 : id_ytsu.zl 6 16 (0, false) (1, false) (bls 2)
kcheck ck_ytsu_02 : id_ytsu.zl 6 16 (0, false) (1, true) (bls 2)
kcheck ck_ytsu_03 : id_ytsu.zl 6 16 (0, false) (2, false) (bls 2)
kcheck ck_ytsu_04 : id_ytsu.zl 6 16 (0, false) (2, true) (bls 2)
theorem row_ytsu_0 : id_ytsu.Row 6 16 2 0 := ⟨ck_ytsu_00, ck_ytsu_01, ck_ytsu_02, ck_ytsu_03, ck_ytsu_04⟩
kcheck ck_ytsu_10 : id_ytsu.zl 6 16 (1, false) (0, false) (bls 2)
kcheck ck_ytsu_11 : id_ytsu.zl 6 16 (1, false) (1, false) (bls 2)
kcheck ck_ytsu_12 : id_ytsu.zl 6 16 (1, false) (1, true) (bls 2)
kcheck ck_ytsu_13 : id_ytsu.zl 6 16 (1, false) (2, false) (bls 2)
kcheck ck_ytsu_14 : id_ytsu.zl 6 16 (1, false) (2, true) (bls 2)
theorem row_ytsu_1 : id_ytsu.Row 6 16 2 1 := ⟨ck_ytsu_10, ck_ytsu_11, ck_ytsu_12, ck_ytsu_13, ck_ytsu_14⟩
kcheck ck_ytsu_20 : id_ytsu.zl 6 16 (2, false) (0, false) (bls 2)
kcheck ck_ytsu_21 : id_ytsu.zl 6 16 (2, false) (1, false) (bls 2)
kcheck ck_ytsu_22 : id_ytsu.zl 6 16 (2, false) (1, true) (bls 2)
kcheck ck_ytsu_23 : id_ytsu.zl 6 16 (2, false) (2, false) (bls 2)
kcheck ck_ytsu_24 : id_ytsu.zl 6 16 (2, false) (2, true) (bls 2)
theorem row_ytsu_2 : id_ytsu.Row 6 16 2 2 := ⟨ck_ytsu_20, ck_ytsu_21, ck_ytsu_22, ck_ytsu_23, ck_ytsu_24⟩
kcheck ck_ytsu_30 : id_ytsu.zl 6 16 (3, false) (0, false) (bls 2)
kcheck ck_ytsu_31 : id_ytsu.zl 6 16 (3, false) (1, false) (bls 2)
kcheck ck_ytsu_32 : id_ytsu.zl 6 16 (3, false) (1, true) (bls 2)
kcheck ck_ytsu_33 : id_ytsu.zl 6 16 (3, false) (2, false) (bls 2)
kcheck ck_ytsu_34 : id_ytsu.zl 6 16 (3, false) (2, true) (bls 2)
theorem row_ytsu_3 : id_ytsu.Row 6 16 2 3 := ⟨ck_ytsu_30, ck_ytsu_31, ck_ytsu_32, ck_ytsu_33, ck_ytsu_34⟩
kcheck ck_ytsu_40 : id_ytsu.zl 6 16 (4, false) (0, false) (bls 2)
kcheck ck_ytsu_41 : id_ytsu.zl 6 16 (4, false) (1, false) (bls 2)
kcheck ck_ytsu_42 : id_ytsu.zl 6 16 (4, false) (1, true) (bls 2)
kcheck ck_ytsu_43 : id_ytsu.zl 6 16 (4, false) (2, false) (bls 2)
kcheck ck_ytsu_44 : id_ytsu.zl 6 16 (4, false) (2, true) (bls 2)
theorem row_ytsu_4 : id_ytsu.Row 6 16 2 4 := ⟨ck_ytsu_40, ck_ytsu_41, ck_ytsu_42, ck_ytsu_43, ck_ytsu_44⟩
theorem z_ytsu {R : Type*} [CommRing R] (x : Fin 7 → R) : id_ytsu.ev x = 0 :=
  E.done (by norm_num) sz_ytsu pc_ytsu row_ytsu_0 row_ytsu_1 row_ytsu_2 row_ytsu_3 row_ytsu_4 x
end Ring5
