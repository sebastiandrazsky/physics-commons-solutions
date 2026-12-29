import Ring.Chk
import Ring.PolysA
import Ring.PolysB
set_option Elab.async false
namespace Ring5
/-- identity `max0v` -/
noncomputable def id_max0v : E := (.sub (.mul (.mul (.add (.add (.mul (.var 1) (.var 1)) (.mul (.sub (.var 2) (.con (2))) (.var 1))) (.con (1))) (.add (.sub (.mul (.mul (.var 3) (.var 3)) (.mul (.var 1) (.var 1))) (.mul (.sub (.add (.con (1)) (.mul (.var 3) (.var 3))) (.mul (.mul (.var 3) (.var 3)) (.var 2))) (.var 1))) (.con (1)))) (.sub (.sub (.mul (.sub (.var 0) (.var 1)) (.sub (.mul (.at XA 0 0) (.at btA 0 1)) (.mul (.at btA 0 0) (.at XA 0 1)))) (.mul (.con (-1)) (.mul (.at XA 0 0) (.at btA 0 0)))) (.mul (.mul (.sub (.var 0) (.var 1)) (.sub (.var 0) (.var 1))) (.sub (.mul (.at apA 0 0) (.at asA 0 1)) (.mul (.at asA 0 0) (.at apA 0 1)))))) (.sub (.add (.mul (.at NttA 0 0) (.at atA 1 0)) (.mul (.mul (.sub (.var 0) (.var 1)) (.sub (.var 0) (.var 1))) (.add (.mul (.at NtpA 0 0) (.at apA 1 0)) (.mul (.at NtsA 0 0) (.at asA 1 0))))) (.mul (.at rtA 0 0) (.at XA 1 0))))
kcheck sz_max0v : id_max0v.sz 10 17 4
kcheck pc_max0v : id_max0v.pc
kcheck ck_max0v_00 : id_max0v.zl 10 17 (0, false) (0, false) (bls 4)
kcheck ck_max0v_01 : id_max0v.zl 10 17 (0, false) (1, false) (bls 4)
kcheck ck_max0v_02 : id_max0v.zl 10 17 (0, false) (1, true) (bls 4)
kcheck ck_max0v_03 : id_max0v.zl 10 17 (0, false) (2, false) (bls 4)
kcheck ck_max0v_04 : id_max0v.zl 10 17 (0, false) (2, true) (bls 4)
theorem row_max0v_0 : id_max0v.Row 10 17 4 0 := ⟨ck_max0v_00, ck_max0v_01, ck_max0v_02, ck_max0v_03, ck_max0v_04⟩
kcheck ck_max0v_10 : id_max0v.zl 10 17 (1, false) (0, false) (bls 4)
kcheck ck_max0v_11 : id_max0v.zl 10 17 (1, false) (1, false) (bls 4)
kcheck ck_max0v_12 : id_max0v.zl 10 17 (1, false) (1, true) (bls 4)
kcheck ck_max0v_13 : id_max0v.zl 10 17 (1, false) (2, false) (bls 4)
kcheck ck_max0v_14 : id_max0v.zl 10 17 (1, false) (2, true) (bls 4)
theorem row_max0v_1 : id_max0v.Row 10 17 4 1 := ⟨ck_max0v_10, ck_max0v_11, ck_max0v_12, ck_max0v_13, ck_max0v_14⟩
kcheck ck_max0v_20 : id_max0v.zl 10 17 (2, false) (0, false) (bls 4)
kcheck ck_max0v_21 : id_max0v.zl 10 17 (2, false) (1, false) (bls 4)
kcheck ck_max0v_22 : id_max0v.zl 10 17 (2, false) (1, true) (bls 4)
kcheck ck_max0v_23 : id_max0v.zl 10 17 (2, false) (2, false) (bls 4)
kcheck ck_max0v_24 : id_max0v.zl 10 17 (2, false) (2, true) (bls 4)
theorem row_max0v_2 : id_max0v.Row 10 17 4 2 := ⟨ck_max0v_20, ck_max0v_21, ck_max0v_22, ck_max0v_23, ck_max0v_24⟩
kcheck ck_max0v_30 : id_max0v.zl 10 17 (3, false) (0, false) (bls 4)
kcheck ck_max0v_31 : id_max0v.zl 10 17 (3, false) (1, false) (bls 4)
kcheck ck_max0v_32 : id_max0v.zl 10 17 (3, false) (1, true) (bls 4)
kcheck ck_max0v_33 : id_max0v.zl 10 17 (3, false) (2, false) (bls 4)
kcheck ck_max0v_34 : id_max0v.zl 10 17 (3, false) (2, true) (bls 4)
theorem row_max0v_3 : id_max0v.Row 10 17 4 3 := ⟨ck_max0v_30, ck_max0v_31, ck_max0v_32, ck_max0v_33, ck_max0v_34⟩
kcheck ck_max0v_40 : id_max0v.zl 10 17 (4, false) (0, false) (bls 4)
kcheck ck_max0v_41 : id_max0v.zl 10 17 (4, false) (1, false) (bls 4)
kcheck ck_max0v_42 : id_max0v.zl 10 17 (4, false) (1, true) (bls 4)
kcheck ck_max0v_43 : id_max0v.zl 10 17 (4, false) (2, false) (bls 4)
kcheck ck_max0v_44 : id_max0v.zl 10 17 (4, false) (2, true) (bls 4)
theorem row_max0v_4 : id_max0v.Row 10 17 4 4 := ⟨ck_max0v_40, ck_max0v_41, ck_max0v_42, ck_max0v_43, ck_max0v_44⟩
theorem z_max0v {R : Type*} [CommRing R] (x : Fin 7 → R) : id_max0v.ev x = 0 :=
  E.done (by norm_num) sz_max0v pc_max0v row_max0v_0 row_max0v_1 row_max0v_2 row_max0v_3 row_max0v_4 x
end Ring5
