import Ring.Chk
import Ring.PolysA
import Ring.PolysB
set_option Elab.async false
namespace Ring5
/-- identity `yd1v` -/
noncomputable def id_yd1v : E := (.sub (.mul (.mul (.add (.add (.mul (.var 1) (.var 1)) (.mul (.sub (.var 2) (.con (2))) (.var 1))) (.con (1))) (.add (.sub (.mul (.mul (.var 3) (.var 3)) (.mul (.var 1) (.var 1))) (.mul (.sub (.add (.con (1)) (.mul (.var 3) (.var 3))) (.mul (.mul (.var 3) (.var 3)) (.var 2))) (.var 1))) (.con (1)))) (.sub (.sub (.mul (.sub (.var 0) (.var 1)) (.sub (.mul (.at XA 0 0) (.at yd1A 0 1)) (.mul (.at yd1A 0 0) (.at XA 0 1)))) (.mul (.con (-1)) (.mul (.at XA 0 0) (.at yd1A 0 0)))) (.mul (.mul (.sub (.var 0) (.var 1)) (.sub (.var 0) (.var 1))) (.sub (.sub (.mul (.at bpA 0 0) (.at apA 0 1)) (.mul (.at apA 0 0) (.at bpA 0 1))) (.sub (.mul (.at bsA 0 0) (.at asA 0 1)) (.mul (.at asA 0 0) (.at bsA 0 1))))))) (.sub (.add (.mul (.mul (.sub (.var 0) (.var 1)) (.sub (.var 0) (.var 1))) (.add (.sub (.sub (.mul (.at GtpA 0 0) (.at NtpA 1 0)) (.mul (.at apA 0 0) (.at rpA 1 0))) (.mul (.at GtsA 0 0) (.at NtsA 1 0))) (.mul (.at asA 0 0) (.at rsA 1 0)))) (.mul (.at GppA 0 0) (.at NppA 1 0))) (.mul (.at GssA 0 0) (.at NssA 1 0))))
kcheck sz_yd1v : id_yd1v.sz 10 17 3
kcheck pc_yd1v : id_yd1v.pc
kcheck ck_yd1v_00 : id_yd1v.zl 10 17 (0, false) (0, false) (bls 3)
kcheck ck_yd1v_01 : id_yd1v.zl 10 17 (0, false) (1, false) (bls 3)
kcheck ck_yd1v_02 : id_yd1v.zl 10 17 (0, false) (1, true) (bls 3)
kcheck ck_yd1v_03 : id_yd1v.zl 10 17 (0, false) (2, false) (bls 3)
kcheck ck_yd1v_04 : id_yd1v.zl 10 17 (0, false) (2, true) (bls 3)
theorem row_yd1v_0 : id_yd1v.Row 10 17 3 0 := ⟨ck_yd1v_00, ck_yd1v_01, ck_yd1v_02, ck_yd1v_03, ck_yd1v_04⟩
kcheck ck_yd1v_10 : id_yd1v.zl 10 17 (1, false) (0, false) (bls 3)
kcheck ck_yd1v_11 : id_yd1v.zl 10 17 (1, false) (1, false) (bls 3)
kcheck ck_yd1v_12 : id_yd1v.zl 10 17 (1, false) (1, true) (bls 3)
kcheck ck_yd1v_13 : id_yd1v.zl 10 17 (1, false) (2, false) (bls 3)
kcheck ck_yd1v_14 : id_yd1v.zl 10 17 (1, false) (2, true) (bls 3)
theorem row_yd1v_1 : id_yd1v.Row 10 17 3 1 := ⟨ck_yd1v_10, ck_yd1v_11, ck_yd1v_12, ck_yd1v_13, ck_yd1v_14⟩
kcheck ck_yd1v_20 : id_yd1v.zl 10 17 (2, false) (0, false) (bls 3)
kcheck ck_yd1v_21 : id_yd1v.zl 10 17 (2, false) (1, false) (bls 3)
kcheck ck_yd1v_22 : id_yd1v.zl 10 17 (2, false) (1, true) (bls 3)
kcheck ck_yd1v_23 : id_yd1v.zl 10 17 (2, false) (2, false) (bls 3)
kcheck ck_yd1v_24 : id_yd1v.zl 10 17 (2, false) (2, true) (bls 3)
theorem row_yd1v_2 : id_yd1v.Row 10 17 3 2 := ⟨ck_yd1v_20, ck_yd1v_21, ck_yd1v_22, ck_yd1v_23, ck_yd1v_24⟩
kcheck ck_yd1v_30 : id_yd1v.zl 10 17 (3, false) (0, false) (bls 3)
kcheck ck_yd1v_31 : id_yd1v.zl 10 17 (3, false) (1, false) (bls 3)
kcheck ck_yd1v_32 : id_yd1v.zl 10 17 (3, false) (1, true) (bls 3)
kcheck ck_yd1v_33 : id_yd1v.zl 10 17 (3, false) (2, false) (bls 3)
kcheck ck_yd1v_34 : id_yd1v.zl 10 17 (3, false) (2, true) (bls 3)
theorem row_yd1v_3 : id_yd1v.Row 10 17 3 3 := ⟨ck_yd1v_30, ck_yd1v_31, ck_yd1v_32, ck_yd1v_33, ck_yd1v_34⟩
kcheck ck_yd1v_40 : id_yd1v.zl 10 17 (4, false) (0, false) (bls 3)
kcheck ck_yd1v_41 : id_yd1v.zl 10 17 (4, false) (1, false) (bls 3)
kcheck ck_yd1v_42 : id_yd1v.zl 10 17 (4, false) (1, true) (bls 3)
kcheck ck_yd1v_43 : id_yd1v.zl 10 17 (4, false) (2, false) (bls 3)
kcheck ck_yd1v_44 : id_yd1v.zl 10 17 (4, false) (2, true) (bls 3)
theorem row_yd1v_4 : id_yd1v.Row 10 17 3 4 := ⟨ck_yd1v_40, ck_yd1v_41, ck_yd1v_42, ck_yd1v_43, ck_yd1v_44⟩
theorem z_yd1v {R : Type*} [CommRing R] (x : Fin 7 → R) : id_yd1v.ev x = 0 :=
  E.done (by norm_num) sz_yd1v pc_yd1v row_yd1v_0 row_yd1v_1 row_yd1v_2 row_yd1v_3 row_yd1v_4 x
end Ring5
