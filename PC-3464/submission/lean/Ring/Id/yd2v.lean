import Ring.Chk
import Ring.PolysA
import Ring.PolysB
set_option Elab.async false
namespace Ring5
/-- identity `yd2v` -/
noncomputable def id_yd2v : E := (.sub (.sub (.mul (.mul (.add (.add (.mul (.var 1) (.var 1)) (.mul (.sub (.var 2) (.con (2))) (.var 1))) (.con (1))) (.add (.sub (.mul (.mul (.var 3) (.var 3)) (.mul (.var 1) (.var 1))) (.mul (.sub (.add (.con (1)) (.mul (.var 3) (.var 3))) (.mul (.mul (.var 3) (.var 3)) (.var 2))) (.var 1))) (.con (1)))) (.sub (.sub (.mul (.sub (.var 0) (.var 1)) (.sub (.mul (.at XA 0 0) (.at yd2A 0 1)) (.mul (.at yd2A 0 0) (.at XA 0 1)))) (.mul (.con (-2)) (.mul (.at XA 0 0) (.at yd2A 0 0)))) (.mul (.sub (.var 0) (.var 1)) (.sub (.add (.mul (.sub (.var 0) (.var 1)) (.sub (.mul (.at btA 0 0) (.at atA 0 1)) (.mul (.at atA 0 0) (.at btA 0 1)))) (.mul (.con (-1)) (.mul (.at btA 0 0) (.at atA 0 0)))) (.mul (.mul (.sub (.var 0) (.var 1)) (.sub (.var 0) (.var 1))) (.sub (.mul (.at bpA 0 0) (.at apA 0 1)) (.mul (.at apA 0 0) (.at bpA 0 1)))))))) (.sub (.add (.mul (.sub (.var 0) (.var 1)) (.sub (.mul (.at GttA 0 0) (.at NttA 1 0)) (.mul (.at atA 0 0) (.at rtA 1 0)))) (.mul (.mul (.sub (.var 0) (.var 1)) (.sub (.var 0) (.var 1))) (.add (.mul (.at GtpA 0 0) (.sub (.mul (.sub (.var 0) (.var 1)) (.at NtpA 1 0)) (.mul (.con (-2)) (.at NtpA 0 0)))) (.mul (.at GtsA 0 0) (.sub (.mul (.sub (.var 0) (.var 1)) (.at NtsA 1 0)) (.mul (.con (-2)) (.at NtsA 0 0))))))) (.mul (.sub (.var 0) (.var 1)) (.add (.add (.mul (.mul (.sub (.var 0) (.var 1)) (.sub (.var 0) (.var 1))) (.sub (.mul (.at GtpA 0 0) (.at NtpA 1 0)) (.mul (.at apA 0 0) (.at rpA 1 0)))) (.mul (.at GppA 0 0) (.at NppA 1 0))) (.mul (.at GpsA 0 0) (.at NpsA 1 0)))))) (.mul (.con (-2)) (.mul (.mul (.mul (.add (.add (.mul (.var 0) (.var 0)) (.mul (.sub (.var 2) (.con (2))) (.var 0))) (.con (1))) (.add (.sub (.mul (.mul (.var 3) (.var 3)) (.mul (.var 0) (.var 0))) (.mul (.sub (.add (.con (1)) (.mul (.var 3) (.var 3))) (.mul (.mul (.var 3) (.var 3)) (.var 2))) (.var 0))) (.con (1)))) (.mul (.add (.add (.mul (.var 1) (.var 1)) (.mul (.sub (.var 2) (.con (2))) (.var 1))) (.con (1))) (.add (.sub (.mul (.mul (.var 3) (.var 3)) (.mul (.var 1) (.var 1))) (.mul (.sub (.add (.con (1)) (.mul (.var 3) (.var 3))) (.mul (.mul (.var 3) (.var 3)) (.var 2))) (.var 1))) (.con (1))))) (.mul (.at XA 0 0) (.at XA 0 0)))))
kcheck sz_yd2v : id_yd2v.sz 11 17 3
kcheck pc_yd2v : id_yd2v.pc
kcheck ck_yd2v_00 : id_yd2v.zl 11 17 (0, false) (0, false) (bls 3)
kcheck ck_yd2v_01 : id_yd2v.zl 11 17 (0, false) (1, false) (bls 3)
kcheck ck_yd2v_02 : id_yd2v.zl 11 17 (0, false) (1, true) (bls 3)
kcheck ck_yd2v_03 : id_yd2v.zl 11 17 (0, false) (2, false) (bls 3)
kcheck ck_yd2v_04 : id_yd2v.zl 11 17 (0, false) (2, true) (bls 3)
theorem row_yd2v_0 : id_yd2v.Row 11 17 3 0 := ⟨ck_yd2v_00, ck_yd2v_01, ck_yd2v_02, ck_yd2v_03, ck_yd2v_04⟩
kcheck ck_yd2v_10 : id_yd2v.zl 11 17 (1, false) (0, false) (bls 3)
kcheck ck_yd2v_11 : id_yd2v.zl 11 17 (1, false) (1, false) (bls 3)
kcheck ck_yd2v_12 : id_yd2v.zl 11 17 (1, false) (1, true) (bls 3)
kcheck ck_yd2v_13 : id_yd2v.zl 11 17 (1, false) (2, false) (bls 3)
kcheck ck_yd2v_14 : id_yd2v.zl 11 17 (1, false) (2, true) (bls 3)
theorem row_yd2v_1 : id_yd2v.Row 11 17 3 1 := ⟨ck_yd2v_10, ck_yd2v_11, ck_yd2v_12, ck_yd2v_13, ck_yd2v_14⟩
kcheck ck_yd2v_20 : id_yd2v.zl 11 17 (2, false) (0, false) (bls 3)
kcheck ck_yd2v_21 : id_yd2v.zl 11 17 (2, false) (1, false) (bls 3)
kcheck ck_yd2v_22 : id_yd2v.zl 11 17 (2, false) (1, true) (bls 3)
kcheck ck_yd2v_23 : id_yd2v.zl 11 17 (2, false) (2, false) (bls 3)
kcheck ck_yd2v_24 : id_yd2v.zl 11 17 (2, false) (2, true) (bls 3)
theorem row_yd2v_2 : id_yd2v.Row 11 17 3 2 := ⟨ck_yd2v_20, ck_yd2v_21, ck_yd2v_22, ck_yd2v_23, ck_yd2v_24⟩
kcheck ck_yd2v_30 : id_yd2v.zl 11 17 (3, false) (0, false) (bls 3)
kcheck ck_yd2v_31 : id_yd2v.zl 11 17 (3, false) (1, false) (bls 3)
kcheck ck_yd2v_32 : id_yd2v.zl 11 17 (3, false) (1, true) (bls 3)
kcheck ck_yd2v_33 : id_yd2v.zl 11 17 (3, false) (2, false) (bls 3)
kcheck ck_yd2v_34 : id_yd2v.zl 11 17 (3, false) (2, true) (bls 3)
theorem row_yd2v_3 : id_yd2v.Row 11 17 3 3 := ⟨ck_yd2v_30, ck_yd2v_31, ck_yd2v_32, ck_yd2v_33, ck_yd2v_34⟩
kcheck ck_yd2v_40 : id_yd2v.zl 11 17 (4, false) (0, false) (bls 3)
kcheck ck_yd2v_41 : id_yd2v.zl 11 17 (4, false) (1, false) (bls 3)
kcheck ck_yd2v_42 : id_yd2v.zl 11 17 (4, false) (1, true) (bls 3)
kcheck ck_yd2v_43 : id_yd2v.zl 11 17 (4, false) (2, false) (bls 3)
kcheck ck_yd2v_44 : id_yd2v.zl 11 17 (4, false) (2, true) (bls 3)
theorem row_yd2v_4 : id_yd2v.Row 11 17 3 4 := ⟨ck_yd2v_40, ck_yd2v_41, ck_yd2v_42, ck_yd2v_43, ck_yd2v_44⟩
theorem z_yd2v {R : Type*} [CommRing R] (x : Fin 7 → R) : id_yd2v.ev x = 0 :=
  E.done (by norm_num) sz_yd2v pc_yd2v row_yd2v_0 row_yd2v_1 row_yd2v_2 row_yd2v_3 row_yd2v_4 x
end Ring5
