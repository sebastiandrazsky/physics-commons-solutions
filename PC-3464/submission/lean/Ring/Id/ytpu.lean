import Ring.Chk
import Ring.PolysA
import Ring.PolysB
set_option Elab.async false
namespace Ring5
/-- identity `ytpu` -/
noncomputable def id_ytpu : E := (.sub (.mul (.mul (.add (.add (.mul (.var 0) (.var 0)) (.mul (.sub (.var 2) (.con (2))) (.var 0))) (.con (1))) (.add (.sub (.mul (.mul (.var 3) (.var 3)) (.mul (.var 0) (.var 0))) (.mul (.sub (.add (.con (1)) (.mul (.var 3) (.var 3))) (.mul (.mul (.var 3) (.var 3)) (.var 2))) (.var 0))) (.con (1)))) (.sub (.sub (.mul (.at XA 0 0) (.at ytpA 1 0)) (.mul (.at ytpA 0 0) (.at XA 1 0))) (.sub (.mul (.at bpA 0 0) (.at atA 1 0)) (.mul (.at atA 0 0) (.at bpA 1 0))))) (.sub (.add (.add (.mul (.at GttA 0 0) (.at NtpA 0 1)) (.mul (.at GtpA 0 0) (.at NppA 0 1))) (.mul (.at GtsA 0 0) (.at NpsA 0 1))) (.mul (.at atA 0 0) (.at rpA 0 1))))
kcheck sz_ytpu : id_ytpu.sz 6 16 2
kcheck pc_ytpu : id_ytpu.pc
kcheck ck_ytpu_00 : id_ytpu.zl 6 16 (0, false) (0, false) (bls 2)
kcheck ck_ytpu_01 : id_ytpu.zl 6 16 (0, false) (1, false) (bls 2)
kcheck ck_ytpu_02 : id_ytpu.zl 6 16 (0, false) (1, true) (bls 2)
kcheck ck_ytpu_03 : id_ytpu.zl 6 16 (0, false) (2, false) (bls 2)
kcheck ck_ytpu_04 : id_ytpu.zl 6 16 (0, false) (2, true) (bls 2)
theorem row_ytpu_0 : id_ytpu.Row 6 16 2 0 := ⟨ck_ytpu_00, ck_ytpu_01, ck_ytpu_02, ck_ytpu_03, ck_ytpu_04⟩
kcheck ck_ytpu_10 : id_ytpu.zl 6 16 (1, false) (0, false) (bls 2)
kcheck ck_ytpu_11 : id_ytpu.zl 6 16 (1, false) (1, false) (bls 2)
kcheck ck_ytpu_12 : id_ytpu.zl 6 16 (1, false) (1, true) (bls 2)
kcheck ck_ytpu_13 : id_ytpu.zl 6 16 (1, false) (2, false) (bls 2)
kcheck ck_ytpu_14 : id_ytpu.zl 6 16 (1, false) (2, true) (bls 2)
theorem row_ytpu_1 : id_ytpu.Row 6 16 2 1 := ⟨ck_ytpu_10, ck_ytpu_11, ck_ytpu_12, ck_ytpu_13, ck_ytpu_14⟩
kcheck ck_ytpu_20 : id_ytpu.zl 6 16 (2, false) (0, false) (bls 2)
kcheck ck_ytpu_21 : id_ytpu.zl 6 16 (2, false) (1, false) (bls 2)
kcheck ck_ytpu_22 : id_ytpu.zl 6 16 (2, false) (1, true) (bls 2)
kcheck ck_ytpu_23 : id_ytpu.zl 6 16 (2, false) (2, false) (bls 2)
kcheck ck_ytpu_24 : id_ytpu.zl 6 16 (2, false) (2, true) (bls 2)
theorem row_ytpu_2 : id_ytpu.Row 6 16 2 2 := ⟨ck_ytpu_20, ck_ytpu_21, ck_ytpu_22, ck_ytpu_23, ck_ytpu_24⟩
kcheck ck_ytpu_30 : id_ytpu.zl 6 16 (3, false) (0, false) (bls 2)
kcheck ck_ytpu_31 : id_ytpu.zl 6 16 (3, false) (1, false) (bls 2)
kcheck ck_ytpu_32 : id_ytpu.zl 6 16 (3, false) (1, true) (bls 2)
kcheck ck_ytpu_33 : id_ytpu.zl 6 16 (3, false) (2, false) (bls 2)
kcheck ck_ytpu_34 : id_ytpu.zl 6 16 (3, false) (2, true) (bls 2)
theorem row_ytpu_3 : id_ytpu.Row 6 16 2 3 := ⟨ck_ytpu_30, ck_ytpu_31, ck_ytpu_32, ck_ytpu_33, ck_ytpu_34⟩
kcheck ck_ytpu_40 : id_ytpu.zl 6 16 (4, false) (0, false) (bls 2)
kcheck ck_ytpu_41 : id_ytpu.zl 6 16 (4, false) (1, false) (bls 2)
kcheck ck_ytpu_42 : id_ytpu.zl 6 16 (4, false) (1, true) (bls 2)
kcheck ck_ytpu_43 : id_ytpu.zl 6 16 (4, false) (2, false) (bls 2)
kcheck ck_ytpu_44 : id_ytpu.zl 6 16 (4, false) (2, true) (bls 2)
theorem row_ytpu_4 : id_ytpu.Row 6 16 2 4 := ⟨ck_ytpu_40, ck_ytpu_41, ck_ytpu_42, ck_ytpu_43, ck_ytpu_44⟩
theorem z_ytpu {R : Type*} [CommRing R] (x : Fin 7 → R) : id_ytpu.ev x = 0 :=
  E.done (by norm_num) sz_ytpu pc_ytpu row_ytpu_0 row_ytpu_1 row_ytpu_2 row_ytpu_3 row_ytpu_4 x
end Ring5
