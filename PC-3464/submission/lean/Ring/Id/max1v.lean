import Ring.Chk
import Ring.PolysA
import Ring.PolysB
set_option Elab.async false
namespace Ring5
/-- identity `max1v` -/
noncomputable def id_max1v : E := (.sub (.mul (.mul (.add (.add (.mul (.var 1) (.var 1)) (.mul (.sub (.var 2) (.con (2))) (.var 1))) (.con (1))) (.add (.sub (.mul (.mul (.var 3) (.var 3)) (.mul (.var 1) (.var 1))) (.mul (.sub (.add (.con (1)) (.mul (.var 3) (.var 3))) (.mul (.mul (.var 3) (.var 3)) (.var 2))) (.var 1))) (.con (1)))) (.add (.sub (.sub (.mul (.at XA 0 0) (.at bpA 0 1)) (.mul (.at bpA 0 0) (.at XA 0 1))) (.mul (.at asA 0 0) (.at atA 0 1))) (.mul (.at atA 0 0) (.at asA 0 1)))) (.sub (.add (.add (.mul (.at NtpA 0 0) (.at atA 1 0)) (.mul (.at NppA 0 0) (.at apA 1 0))) (.mul (.at NpsA 0 0) (.at asA 1 0))) (.mul (.at rpA 0 0) (.at XA 1 0))))
kcheck sz_max1v : id_max1v.sz 8 16 2
kcheck pc_max1v : id_max1v.pc
kcheck ck_max1v_00 : id_max1v.zl 8 16 (0, false) (0, false) (bls 2)
kcheck ck_max1v_01 : id_max1v.zl 8 16 (0, false) (1, false) (bls 2)
kcheck ck_max1v_02 : id_max1v.zl 8 16 (0, false) (1, true) (bls 2)
kcheck ck_max1v_03 : id_max1v.zl 8 16 (0, false) (2, false) (bls 2)
kcheck ck_max1v_04 : id_max1v.zl 8 16 (0, false) (2, true) (bls 2)
theorem row_max1v_0 : id_max1v.Row 8 16 2 0 := ⟨ck_max1v_00, ck_max1v_01, ck_max1v_02, ck_max1v_03, ck_max1v_04⟩
kcheck ck_max1v_10 : id_max1v.zl 8 16 (1, false) (0, false) (bls 2)
kcheck ck_max1v_11 : id_max1v.zl 8 16 (1, false) (1, false) (bls 2)
kcheck ck_max1v_12 : id_max1v.zl 8 16 (1, false) (1, true) (bls 2)
kcheck ck_max1v_13 : id_max1v.zl 8 16 (1, false) (2, false) (bls 2)
kcheck ck_max1v_14 : id_max1v.zl 8 16 (1, false) (2, true) (bls 2)
theorem row_max1v_1 : id_max1v.Row 8 16 2 1 := ⟨ck_max1v_10, ck_max1v_11, ck_max1v_12, ck_max1v_13, ck_max1v_14⟩
kcheck ck_max1v_20 : id_max1v.zl 8 16 (2, false) (0, false) (bls 2)
kcheck ck_max1v_21 : id_max1v.zl 8 16 (2, false) (1, false) (bls 2)
kcheck ck_max1v_22 : id_max1v.zl 8 16 (2, false) (1, true) (bls 2)
kcheck ck_max1v_23 : id_max1v.zl 8 16 (2, false) (2, false) (bls 2)
kcheck ck_max1v_24 : id_max1v.zl 8 16 (2, false) (2, true) (bls 2)
theorem row_max1v_2 : id_max1v.Row 8 16 2 2 := ⟨ck_max1v_20, ck_max1v_21, ck_max1v_22, ck_max1v_23, ck_max1v_24⟩
kcheck ck_max1v_30 : id_max1v.zl 8 16 (3, false) (0, false) (bls 2)
kcheck ck_max1v_31 : id_max1v.zl 8 16 (3, false) (1, false) (bls 2)
kcheck ck_max1v_32 : id_max1v.zl 8 16 (3, false) (1, true) (bls 2)
kcheck ck_max1v_33 : id_max1v.zl 8 16 (3, false) (2, false) (bls 2)
kcheck ck_max1v_34 : id_max1v.zl 8 16 (3, false) (2, true) (bls 2)
theorem row_max1v_3 : id_max1v.Row 8 16 2 3 := ⟨ck_max1v_30, ck_max1v_31, ck_max1v_32, ck_max1v_33, ck_max1v_34⟩
kcheck ck_max1v_40 : id_max1v.zl 8 16 (4, false) (0, false) (bls 2)
kcheck ck_max1v_41 : id_max1v.zl 8 16 (4, false) (1, false) (bls 2)
kcheck ck_max1v_42 : id_max1v.zl 8 16 (4, false) (1, true) (bls 2)
kcheck ck_max1v_43 : id_max1v.zl 8 16 (4, false) (2, false) (bls 2)
kcheck ck_max1v_44 : id_max1v.zl 8 16 (4, false) (2, true) (bls 2)
theorem row_max1v_4 : id_max1v.Row 8 16 2 4 := ⟨ck_max1v_40, ck_max1v_41, ck_max1v_42, ck_max1v_43, ck_max1v_44⟩
theorem z_max1v {R : Type*} [CommRing R] (x : Fin 7 → R) : id_max1v.ev x = 0 :=
  E.done (by norm_num) sz_max1v pc_max1v row_max1v_0 row_max1v_1 row_max1v_2 row_max1v_3 row_max1v_4 x
end Ring5
