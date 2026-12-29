import Ring.Chk
import Ring.PolysA
import Ring.PolysB
set_option Elab.async false
namespace Ring5
/-- identity `yd1u` -/
noncomputable def id_yd1u : E := (.sub (.mul (.mul (.add (.add (.mul (.var 0) (.var 0)) (.mul (.sub (.var 2) (.con (2))) (.var 0))) (.con (1))) (.add (.sub (.mul (.mul (.var 3) (.var 3)) (.mul (.var 0) (.var 0))) (.mul (.sub (.add (.con (1)) (.mul (.var 3) (.var 3))) (.mul (.mul (.var 3) (.var 3)) (.var 2))) (.var 0))) (.con (1)))) (.sub (.sub (.mul (.sub (.var 0) (.var 1)) (.sub (.mul (.at XA 0 0) (.at yd1A 1 0)) (.mul (.at yd1A 0 0) (.at XA 1 0)))) (.mul (.at XA 0 0) (.at yd1A 0 0))) (.mul (.mul (.sub (.var 0) (.var 1)) (.sub (.var 0) (.var 1))) (.sub (.sub (.mul (.at bpA 0 0) (.at apA 1 0)) (.mul (.at apA 0 0) (.at bpA 1 0))) (.sub (.mul (.at bsA 0 0) (.at asA 1 0)) (.mul (.at asA 0 0) (.at bsA 1 0))))))) (.sub (.add (.mul (.mul (.sub (.var 0) (.var 1)) (.sub (.var 0) (.var 1))) (.add (.sub (.sub (.mul (.at GtpA 0 0) (.at NtpA 0 1)) (.mul (.at apA 0 0) (.at rpA 0 1))) (.mul (.at GtsA 0 0) (.at NtsA 0 1))) (.mul (.at asA 0 0) (.at rsA 0 1)))) (.mul (.at GppA 0 0) (.at NppA 0 1))) (.mul (.at GssA 0 0) (.at NssA 0 1))))
kcheck sz_yd1u : id_yd1u.sz 8 17 3
kcheck pc_yd1u : id_yd1u.pc
kcheck ck_yd1u_00 : id_yd1u.zl 8 17 (0, false) (0, false) (bls 3)
kcheck ck_yd1u_01 : id_yd1u.zl 8 17 (0, false) (1, false) (bls 3)
kcheck ck_yd1u_02 : id_yd1u.zl 8 17 (0, false) (1, true) (bls 3)
kcheck ck_yd1u_03 : id_yd1u.zl 8 17 (0, false) (2, false) (bls 3)
kcheck ck_yd1u_04 : id_yd1u.zl 8 17 (0, false) (2, true) (bls 3)
theorem row_yd1u_0 : id_yd1u.Row 8 17 3 0 := ⟨ck_yd1u_00, ck_yd1u_01, ck_yd1u_02, ck_yd1u_03, ck_yd1u_04⟩
kcheck ck_yd1u_10 : id_yd1u.zl 8 17 (1, false) (0, false) (bls 3)
kcheck ck_yd1u_11 : id_yd1u.zl 8 17 (1, false) (1, false) (bls 3)
kcheck ck_yd1u_12 : id_yd1u.zl 8 17 (1, false) (1, true) (bls 3)
kcheck ck_yd1u_13 : id_yd1u.zl 8 17 (1, false) (2, false) (bls 3)
kcheck ck_yd1u_14 : id_yd1u.zl 8 17 (1, false) (2, true) (bls 3)
theorem row_yd1u_1 : id_yd1u.Row 8 17 3 1 := ⟨ck_yd1u_10, ck_yd1u_11, ck_yd1u_12, ck_yd1u_13, ck_yd1u_14⟩
kcheck ck_yd1u_20 : id_yd1u.zl 8 17 (2, false) (0, false) (bls 3)
kcheck ck_yd1u_21 : id_yd1u.zl 8 17 (2, false) (1, false) (bls 3)
kcheck ck_yd1u_22 : id_yd1u.zl 8 17 (2, false) (1, true) (bls 3)
kcheck ck_yd1u_23 : id_yd1u.zl 8 17 (2, false) (2, false) (bls 3)
kcheck ck_yd1u_24 : id_yd1u.zl 8 17 (2, false) (2, true) (bls 3)
theorem row_yd1u_2 : id_yd1u.Row 8 17 3 2 := ⟨ck_yd1u_20, ck_yd1u_21, ck_yd1u_22, ck_yd1u_23, ck_yd1u_24⟩
kcheck ck_yd1u_30 : id_yd1u.zl 8 17 (3, false) (0, false) (bls 3)
kcheck ck_yd1u_31 : id_yd1u.zl 8 17 (3, false) (1, false) (bls 3)
kcheck ck_yd1u_32 : id_yd1u.zl 8 17 (3, false) (1, true) (bls 3)
kcheck ck_yd1u_33 : id_yd1u.zl 8 17 (3, false) (2, false) (bls 3)
kcheck ck_yd1u_34 : id_yd1u.zl 8 17 (3, false) (2, true) (bls 3)
theorem row_yd1u_3 : id_yd1u.Row 8 17 3 3 := ⟨ck_yd1u_30, ck_yd1u_31, ck_yd1u_32, ck_yd1u_33, ck_yd1u_34⟩
kcheck ck_yd1u_40 : id_yd1u.zl 8 17 (4, false) (0, false) (bls 3)
kcheck ck_yd1u_41 : id_yd1u.zl 8 17 (4, false) (1, false) (bls 3)
kcheck ck_yd1u_42 : id_yd1u.zl 8 17 (4, false) (1, true) (bls 3)
kcheck ck_yd1u_43 : id_yd1u.zl 8 17 (4, false) (2, false) (bls 3)
kcheck ck_yd1u_44 : id_yd1u.zl 8 17 (4, false) (2, true) (bls 3)
theorem row_yd1u_4 : id_yd1u.Row 8 17 3 4 := ⟨ck_yd1u_40, ck_yd1u_41, ck_yd1u_42, ck_yd1u_43, ck_yd1u_44⟩
theorem z_yd1u {R : Type*} [CommRing R] (x : Fin 7 → R) : id_yd1u.ev x = 0 :=
  E.done (by norm_num) sz_yd1u pc_yd1u row_yd1u_0 row_yd1u_1 row_yd1u_2 row_yd1u_3 row_yd1u_4 x
end Ring5
