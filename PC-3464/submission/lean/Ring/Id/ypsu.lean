import Ring.Chk
import Ring.PolysA
import Ring.PolysB
set_option Elab.async false
namespace Ring5
/-- identity `ypsu` -/
noncomputable def id_ypsu : E := (.sub (.mul (.mul (.add (.add (.mul (.var 0) (.var 0)) (.mul (.sub (.var 2) (.con (2))) (.var 0))) (.con (1))) (.add (.sub (.mul (.mul (.var 3) (.var 3)) (.mul (.var 0) (.var 0))) (.mul (.sub (.add (.con (1)) (.mul (.var 3) (.var 3))) (.mul (.mul (.var 3) (.var 3)) (.var 2))) (.var 0))) (.con (1)))) (.sub (.sub (.mul (.sub (.var 0) (.var 1)) (.sub (.mul (.at XA 0 0) (.at ypsA 1 0)) (.mul (.at ypsA 0 0) (.at XA 1 0)))) (.mul (.at XA 0 0) (.at ypsA 0 0))) (.mul (.mul (.sub (.var 0) (.var 1)) (.sub (.var 0) (.var 1))) (.sub (.mul (.at bsA 0 0) (.at apA 1 0)) (.mul (.at apA 0 0) (.at bsA 1 0)))))) (.add (.add (.mul (.mul (.sub (.var 0) (.var 1)) (.sub (.var 0) (.var 1))) (.sub (.mul (.at GtpA 0 0) (.at NtsA 0 1)) (.mul (.at apA 0 0) (.at rsA 0 1)))) (.mul (.at GppA 0 0) (.at NpsA 0 1))) (.mul (.at GpsA 0 0) (.at NssA 0 1))))
kcheck sz_ypsu : id_ypsu.sz 8 17 3
kcheck pc_ypsu : id_ypsu.pc
kcheck ck_ypsu_00 : id_ypsu.zl 8 17 (0, false) (0, false) (bls 3)
kcheck ck_ypsu_01 : id_ypsu.zl 8 17 (0, false) (1, false) (bls 3)
kcheck ck_ypsu_02 : id_ypsu.zl 8 17 (0, false) (1, true) (bls 3)
kcheck ck_ypsu_03 : id_ypsu.zl 8 17 (0, false) (2, false) (bls 3)
kcheck ck_ypsu_04 : id_ypsu.zl 8 17 (0, false) (2, true) (bls 3)
theorem row_ypsu_0 : id_ypsu.Row 8 17 3 0 := ⟨ck_ypsu_00, ck_ypsu_01, ck_ypsu_02, ck_ypsu_03, ck_ypsu_04⟩
kcheck ck_ypsu_10 : id_ypsu.zl 8 17 (1, false) (0, false) (bls 3)
kcheck ck_ypsu_11 : id_ypsu.zl 8 17 (1, false) (1, false) (bls 3)
kcheck ck_ypsu_12 : id_ypsu.zl 8 17 (1, false) (1, true) (bls 3)
kcheck ck_ypsu_13 : id_ypsu.zl 8 17 (1, false) (2, false) (bls 3)
kcheck ck_ypsu_14 : id_ypsu.zl 8 17 (1, false) (2, true) (bls 3)
theorem row_ypsu_1 : id_ypsu.Row 8 17 3 1 := ⟨ck_ypsu_10, ck_ypsu_11, ck_ypsu_12, ck_ypsu_13, ck_ypsu_14⟩
kcheck ck_ypsu_20 : id_ypsu.zl 8 17 (2, false) (0, false) (bls 3)
kcheck ck_ypsu_21 : id_ypsu.zl 8 17 (2, false) (1, false) (bls 3)
kcheck ck_ypsu_22 : id_ypsu.zl 8 17 (2, false) (1, true) (bls 3)
kcheck ck_ypsu_23 : id_ypsu.zl 8 17 (2, false) (2, false) (bls 3)
kcheck ck_ypsu_24 : id_ypsu.zl 8 17 (2, false) (2, true) (bls 3)
theorem row_ypsu_2 : id_ypsu.Row 8 17 3 2 := ⟨ck_ypsu_20, ck_ypsu_21, ck_ypsu_22, ck_ypsu_23, ck_ypsu_24⟩
kcheck ck_ypsu_30 : id_ypsu.zl 8 17 (3, false) (0, false) (bls 3)
kcheck ck_ypsu_31 : id_ypsu.zl 8 17 (3, false) (1, false) (bls 3)
kcheck ck_ypsu_32 : id_ypsu.zl 8 17 (3, false) (1, true) (bls 3)
kcheck ck_ypsu_33 : id_ypsu.zl 8 17 (3, false) (2, false) (bls 3)
kcheck ck_ypsu_34 : id_ypsu.zl 8 17 (3, false) (2, true) (bls 3)
theorem row_ypsu_3 : id_ypsu.Row 8 17 3 3 := ⟨ck_ypsu_30, ck_ypsu_31, ck_ypsu_32, ck_ypsu_33, ck_ypsu_34⟩
kcheck ck_ypsu_40 : id_ypsu.zl 8 17 (4, false) (0, false) (bls 3)
kcheck ck_ypsu_41 : id_ypsu.zl 8 17 (4, false) (1, false) (bls 3)
kcheck ck_ypsu_42 : id_ypsu.zl 8 17 (4, false) (1, true) (bls 3)
kcheck ck_ypsu_43 : id_ypsu.zl 8 17 (4, false) (2, false) (bls 3)
kcheck ck_ypsu_44 : id_ypsu.zl 8 17 (4, false) (2, true) (bls 3)
theorem row_ypsu_4 : id_ypsu.Row 8 17 3 4 := ⟨ck_ypsu_40, ck_ypsu_41, ck_ypsu_42, ck_ypsu_43, ck_ypsu_44⟩
theorem z_ypsu {R : Type*} [CommRing R] (x : Fin 7 → R) : id_ypsu.ev x = 0 :=
  E.done (by norm_num) sz_ypsu pc_ypsu row_ypsu_0 row_ypsu_1 row_ypsu_2 row_ypsu_3 row_ypsu_4 x
end Ring5
