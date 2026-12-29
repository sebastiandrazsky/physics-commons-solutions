import Ring.Chk
import Ring.PolysA
import Ring.PolysB
set_option Elab.async false
namespace Ring5
/-- identity `yd2u` -/
noncomputable def id_yd2u : E := (.sub (.sub (.mul (.mul (.add (.add (.mul (.var 0) (.var 0)) (.mul (.sub (.var 2) (.con (2))) (.var 0))) (.con (1))) (.add (.sub (.mul (.mul (.var 3) (.var 3)) (.mul (.var 0) (.var 0))) (.mul (.sub (.add (.con (1)) (.mul (.var 3) (.var 3))) (.mul (.mul (.var 3) (.var 3)) (.var 2))) (.var 0))) (.con (1)))) (.sub (.sub (.mul (.sub (.var 0) (.var 1)) (.sub (.mul (.at XA 0 0) (.at yd2A 1 0)) (.mul (.at yd2A 0 0) (.at XA 1 0)))) (.mul (.con (2)) (.mul (.at XA 0 0) (.at yd2A 0 0)))) (.mul (.sub (.var 0) (.var 1)) (.sub (.add (.mul (.sub (.var 0) (.var 1)) (.sub (.mul (.at btA 0 0) (.at atA 1 0)) (.mul (.at atA 0 0) (.at btA 1 0)))) (.mul (.at btA 0 0) (.at atA 0 0))) (.mul (.mul (.sub (.var 0) (.var 1)) (.sub (.var 0) (.var 1))) (.sub (.mul (.at bpA 0 0) (.at apA 1 0)) (.mul (.at apA 0 0) (.at bpA 1 0)))))))) (.sub (.add (.mul (.sub (.var 0) (.var 1)) (.sub (.mul (.at GttA 0 0) (.at NttA 0 1)) (.mul (.at atA 0 0) (.at rtA 0 1)))) (.mul (.mul (.sub (.var 0) (.var 1)) (.sub (.var 0) (.var 1))) (.add (.mul (.at GtpA 0 0) (.sub (.mul (.sub (.var 0) (.var 1)) (.at NtpA 0 1)) (.mul (.con (2)) (.at NtpA 0 0)))) (.mul (.at GtsA 0 0) (.sub (.mul (.sub (.var 0) (.var 1)) (.at NtsA 0 1)) (.mul (.con (2)) (.at NtsA 0 0))))))) (.mul (.sub (.var 0) (.var 1)) (.add (.add (.mul (.mul (.sub (.var 0) (.var 1)) (.sub (.var 0) (.var 1))) (.sub (.mul (.at GtpA 0 0) (.at NtpA 0 1)) (.mul (.at apA 0 0) (.at rpA 0 1)))) (.mul (.at GppA 0 0) (.at NppA 0 1))) (.mul (.at GpsA 0 0) (.at NpsA 0 1)))))) (.mul (.con (2)) (.mul (.mul (.mul (.add (.add (.mul (.var 0) (.var 0)) (.mul (.sub (.var 2) (.con (2))) (.var 0))) (.con (1))) (.add (.sub (.mul (.mul (.var 3) (.var 3)) (.mul (.var 0) (.var 0))) (.mul (.sub (.add (.con (1)) (.mul (.var 3) (.var 3))) (.mul (.mul (.var 3) (.var 3)) (.var 2))) (.var 0))) (.con (1)))) (.mul (.add (.add (.mul (.var 1) (.var 1)) (.mul (.sub (.var 2) (.con (2))) (.var 1))) (.con (1))) (.add (.sub (.mul (.mul (.var 3) (.var 3)) (.mul (.var 1) (.var 1))) (.mul (.sub (.add (.con (1)) (.mul (.var 3) (.var 3))) (.mul (.mul (.var 3) (.var 3)) (.var 2))) (.var 1))) (.con (1))))) (.mul (.at XA 0 0) (.at XA 0 0)))))
kcheck sz_yd2u : id_yd2u.sz 9 17 3
kcheck pc_yd2u : id_yd2u.pc
kcheck ck_yd2u_00 : id_yd2u.zl 9 17 (0, false) (0, false) (bls 3)
kcheck ck_yd2u_01 : id_yd2u.zl 9 17 (0, false) (1, false) (bls 3)
kcheck ck_yd2u_02 : id_yd2u.zl 9 17 (0, false) (1, true) (bls 3)
kcheck ck_yd2u_03 : id_yd2u.zl 9 17 (0, false) (2, false) (bls 3)
kcheck ck_yd2u_04 : id_yd2u.zl 9 17 (0, false) (2, true) (bls 3)
theorem row_yd2u_0 : id_yd2u.Row 9 17 3 0 := ⟨ck_yd2u_00, ck_yd2u_01, ck_yd2u_02, ck_yd2u_03, ck_yd2u_04⟩
kcheck ck_yd2u_10 : id_yd2u.zl 9 17 (1, false) (0, false) (bls 3)
kcheck ck_yd2u_11 : id_yd2u.zl 9 17 (1, false) (1, false) (bls 3)
kcheck ck_yd2u_12 : id_yd2u.zl 9 17 (1, false) (1, true) (bls 3)
kcheck ck_yd2u_13 : id_yd2u.zl 9 17 (1, false) (2, false) (bls 3)
kcheck ck_yd2u_14 : id_yd2u.zl 9 17 (1, false) (2, true) (bls 3)
theorem row_yd2u_1 : id_yd2u.Row 9 17 3 1 := ⟨ck_yd2u_10, ck_yd2u_11, ck_yd2u_12, ck_yd2u_13, ck_yd2u_14⟩
kcheck ck_yd2u_20 : id_yd2u.zl 9 17 (2, false) (0, false) (bls 3)
kcheck ck_yd2u_21 : id_yd2u.zl 9 17 (2, false) (1, false) (bls 3)
kcheck ck_yd2u_22 : id_yd2u.zl 9 17 (2, false) (1, true) (bls 3)
kcheck ck_yd2u_23 : id_yd2u.zl 9 17 (2, false) (2, false) (bls 3)
kcheck ck_yd2u_24 : id_yd2u.zl 9 17 (2, false) (2, true) (bls 3)
theorem row_yd2u_2 : id_yd2u.Row 9 17 3 2 := ⟨ck_yd2u_20, ck_yd2u_21, ck_yd2u_22, ck_yd2u_23, ck_yd2u_24⟩
kcheck ck_yd2u_30 : id_yd2u.zl 9 17 (3, false) (0, false) (bls 3)
kcheck ck_yd2u_31 : id_yd2u.zl 9 17 (3, false) (1, false) (bls 3)
kcheck ck_yd2u_32 : id_yd2u.zl 9 17 (3, false) (1, true) (bls 3)
kcheck ck_yd2u_33 : id_yd2u.zl 9 17 (3, false) (2, false) (bls 3)
kcheck ck_yd2u_34 : id_yd2u.zl 9 17 (3, false) (2, true) (bls 3)
theorem row_yd2u_3 : id_yd2u.Row 9 17 3 3 := ⟨ck_yd2u_30, ck_yd2u_31, ck_yd2u_32, ck_yd2u_33, ck_yd2u_34⟩
kcheck ck_yd2u_40 : id_yd2u.zl 9 17 (4, false) (0, false) (bls 3)
kcheck ck_yd2u_41 : id_yd2u.zl 9 17 (4, false) (1, false) (bls 3)
kcheck ck_yd2u_42 : id_yd2u.zl 9 17 (4, false) (1, true) (bls 3)
kcheck ck_yd2u_43 : id_yd2u.zl 9 17 (4, false) (2, false) (bls 3)
kcheck ck_yd2u_44 : id_yd2u.zl 9 17 (4, false) (2, true) (bls 3)
theorem row_yd2u_4 : id_yd2u.Row 9 17 3 4 := ⟨ck_yd2u_40, ck_yd2u_41, ck_yd2u_42, ck_yd2u_43, ck_yd2u_44⟩
theorem z_yd2u {R : Type*} [CommRing R] (x : Fin 7 → R) : id_yd2u.ev x = 0 :=
  E.done (by norm_num) sz_yd2u pc_yd2u row_yd2u_0 row_yd2u_1 row_yd2u_2 row_yd2u_3 row_yd2u_4 x
end Ring5
