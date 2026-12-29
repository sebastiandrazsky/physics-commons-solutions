import Ring.Chk
import Ring.PolysA
import Ring.PolysB
set_option Elab.async false
namespace Ring5
/-- identity `ytpv` -/
noncomputable def id_ytpv : E := (.sub (.mul (.mul (.add (.add (.mul (.var 1) (.var 1)) (.mul (.sub (.var 2) (.con (2))) (.var 1))) (.con (1))) (.add (.sub (.mul (.mul (.var 3) (.var 3)) (.mul (.var 1) (.var 1))) (.mul (.sub (.add (.con (1)) (.mul (.var 3) (.var 3))) (.mul (.mul (.var 3) (.var 3)) (.var 2))) (.var 1))) (.con (1)))) (.sub (.sub (.mul (.at XA 0 0) (.at ytpA 0 1)) (.mul (.at ytpA 0 0) (.at XA 0 1))) (.sub (.mul (.at bpA 0 0) (.at atA 0 1)) (.mul (.at atA 0 0) (.at bpA 0 1))))) (.sub (.add (.add (.mul (.at GttA 0 0) (.at NtpA 1 0)) (.mul (.at GtpA 0 0) (.at NppA 1 0))) (.mul (.at GtsA 0 0) (.at NpsA 1 0))) (.mul (.at atA 0 0) (.at rpA 1 0))))
kcheck sz_ytpv : id_ytpv.sz 8 16 2
kcheck pc_ytpv : id_ytpv.pc
kcheck ck_ytpv_00 : id_ytpv.zl 8 16 (0, false) (0, false) (bls 2)
kcheck ck_ytpv_01 : id_ytpv.zl 8 16 (0, false) (1, false) (bls 2)
kcheck ck_ytpv_02 : id_ytpv.zl 8 16 (0, false) (1, true) (bls 2)
kcheck ck_ytpv_03 : id_ytpv.zl 8 16 (0, false) (2, false) (bls 2)
kcheck ck_ytpv_04 : id_ytpv.zl 8 16 (0, false) (2, true) (bls 2)
theorem row_ytpv_0 : id_ytpv.Row 8 16 2 0 := ⟨ck_ytpv_00, ck_ytpv_01, ck_ytpv_02, ck_ytpv_03, ck_ytpv_04⟩
kcheck ck_ytpv_10 : id_ytpv.zl 8 16 (1, false) (0, false) (bls 2)
kcheck ck_ytpv_11 : id_ytpv.zl 8 16 (1, false) (1, false) (bls 2)
kcheck ck_ytpv_12 : id_ytpv.zl 8 16 (1, false) (1, true) (bls 2)
kcheck ck_ytpv_13 : id_ytpv.zl 8 16 (1, false) (2, false) (bls 2)
kcheck ck_ytpv_14 : id_ytpv.zl 8 16 (1, false) (2, true) (bls 2)
theorem row_ytpv_1 : id_ytpv.Row 8 16 2 1 := ⟨ck_ytpv_10, ck_ytpv_11, ck_ytpv_12, ck_ytpv_13, ck_ytpv_14⟩
kcheck ck_ytpv_20 : id_ytpv.zl 8 16 (2, false) (0, false) (bls 2)
kcheck ck_ytpv_21 : id_ytpv.zl 8 16 (2, false) (1, false) (bls 2)
kcheck ck_ytpv_22 : id_ytpv.zl 8 16 (2, false) (1, true) (bls 2)
kcheck ck_ytpv_23 : id_ytpv.zl 8 16 (2, false) (2, false) (bls 2)
kcheck ck_ytpv_24 : id_ytpv.zl 8 16 (2, false) (2, true) (bls 2)
theorem row_ytpv_2 : id_ytpv.Row 8 16 2 2 := ⟨ck_ytpv_20, ck_ytpv_21, ck_ytpv_22, ck_ytpv_23, ck_ytpv_24⟩
kcheck ck_ytpv_30 : id_ytpv.zl 8 16 (3, false) (0, false) (bls 2)
kcheck ck_ytpv_31 : id_ytpv.zl 8 16 (3, false) (1, false) (bls 2)
kcheck ck_ytpv_32 : id_ytpv.zl 8 16 (3, false) (1, true) (bls 2)
kcheck ck_ytpv_33 : id_ytpv.zl 8 16 (3, false) (2, false) (bls 2)
kcheck ck_ytpv_34 : id_ytpv.zl 8 16 (3, false) (2, true) (bls 2)
theorem row_ytpv_3 : id_ytpv.Row 8 16 2 3 := ⟨ck_ytpv_30, ck_ytpv_31, ck_ytpv_32, ck_ytpv_33, ck_ytpv_34⟩
kcheck ck_ytpv_40 : id_ytpv.zl 8 16 (4, false) (0, false) (bls 2)
kcheck ck_ytpv_41 : id_ytpv.zl 8 16 (4, false) (1, false) (bls 2)
kcheck ck_ytpv_42 : id_ytpv.zl 8 16 (4, false) (1, true) (bls 2)
kcheck ck_ytpv_43 : id_ytpv.zl 8 16 (4, false) (2, false) (bls 2)
kcheck ck_ytpv_44 : id_ytpv.zl 8 16 (4, false) (2, true) (bls 2)
theorem row_ytpv_4 : id_ytpv.Row 8 16 2 4 := ⟨ck_ytpv_40, ck_ytpv_41, ck_ytpv_42, ck_ytpv_43, ck_ytpv_44⟩
theorem z_ytpv {R : Type*} [CommRing R] (x : Fin 7 → R) : id_ytpv.ev x = 0 :=
  E.done (by norm_num) sz_ytpv pc_ytpv row_ytpv_0 row_ytpv_1 row_ytpv_2 row_ytpv_3 row_ytpv_4 x
end Ring5
