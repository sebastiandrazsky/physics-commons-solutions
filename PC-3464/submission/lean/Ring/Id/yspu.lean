import Ring.Chk
import Ring.PolysA
import Ring.PolysB
set_option Elab.async false
namespace Ring5
/-- identity `yspu` -/
noncomputable def id_yspu : E := (.sub (.mul (.mul (.add (.add (.mul (.var 0) (.var 0)) (.mul (.sub (.var 2) (.con (2))) (.var 0))) (.con (1))) (.add (.sub (.mul (.mul (.var 3) (.var 3)) (.mul (.var 0) (.var 0))) (.mul (.sub (.add (.con (1)) (.mul (.var 3) (.var 3))) (.mul (.mul (.var 3) (.var 3)) (.var 2))) (.var 0))) (.con (1)))) (.sub (.sub (.mul (.sub (.var 0) (.var 1)) (.sub (.mul (.at XA 0 0) (.at yspA 1 0)) (.mul (.at yspA 0 0) (.at XA 1 0)))) (.mul (.at XA 0 0) (.at yspA 0 0))) (.mul (.mul (.sub (.var 0) (.var 1)) (.sub (.var 0) (.var 1))) (.sub (.mul (.at bpA 0 0) (.at asA 1 0)) (.mul (.at asA 0 0) (.at bpA 1 0)))))) (.add (.add (.mul (.mul (.sub (.var 0) (.var 1)) (.sub (.var 0) (.var 1))) (.sub (.mul (.at GtsA 0 0) (.at NtpA 0 1)) (.mul (.at asA 0 0) (.at rpA 0 1)))) (.mul (.at GpsA 0 0) (.at NppA 0 1))) (.mul (.at GssA 0 0) (.at NpsA 0 1))))
kcheck sz_yspu : id_yspu.sz 8 17 3
kcheck pc_yspu : id_yspu.pc
kcheck ck_yspu_00 : id_yspu.zl 8 17 (0, false) (0, false) (bls 3)
kcheck ck_yspu_01 : id_yspu.zl 8 17 (0, false) (1, false) (bls 3)
kcheck ck_yspu_02 : id_yspu.zl 8 17 (0, false) (1, true) (bls 3)
kcheck ck_yspu_03 : id_yspu.zl 8 17 (0, false) (2, false) (bls 3)
kcheck ck_yspu_04 : id_yspu.zl 8 17 (0, false) (2, true) (bls 3)
theorem row_yspu_0 : id_yspu.Row 8 17 3 0 := ⟨ck_yspu_00, ck_yspu_01, ck_yspu_02, ck_yspu_03, ck_yspu_04⟩
kcheck ck_yspu_10 : id_yspu.zl 8 17 (1, false) (0, false) (bls 3)
kcheck ck_yspu_11 : id_yspu.zl 8 17 (1, false) (1, false) (bls 3)
kcheck ck_yspu_12 : id_yspu.zl 8 17 (1, false) (1, true) (bls 3)
kcheck ck_yspu_13 : id_yspu.zl 8 17 (1, false) (2, false) (bls 3)
kcheck ck_yspu_14 : id_yspu.zl 8 17 (1, false) (2, true) (bls 3)
theorem row_yspu_1 : id_yspu.Row 8 17 3 1 := ⟨ck_yspu_10, ck_yspu_11, ck_yspu_12, ck_yspu_13, ck_yspu_14⟩
kcheck ck_yspu_20 : id_yspu.zl 8 17 (2, false) (0, false) (bls 3)
kcheck ck_yspu_21 : id_yspu.zl 8 17 (2, false) (1, false) (bls 3)
kcheck ck_yspu_22 : id_yspu.zl 8 17 (2, false) (1, true) (bls 3)
kcheck ck_yspu_23 : id_yspu.zl 8 17 (2, false) (2, false) (bls 3)
kcheck ck_yspu_24 : id_yspu.zl 8 17 (2, false) (2, true) (bls 3)
theorem row_yspu_2 : id_yspu.Row 8 17 3 2 := ⟨ck_yspu_20, ck_yspu_21, ck_yspu_22, ck_yspu_23, ck_yspu_24⟩
kcheck ck_yspu_30 : id_yspu.zl 8 17 (3, false) (0, false) (bls 3)
kcheck ck_yspu_31 : id_yspu.zl 8 17 (3, false) (1, false) (bls 3)
kcheck ck_yspu_32 : id_yspu.zl 8 17 (3, false) (1, true) (bls 3)
kcheck ck_yspu_33 : id_yspu.zl 8 17 (3, false) (2, false) (bls 3)
kcheck ck_yspu_34 : id_yspu.zl 8 17 (3, false) (2, true) (bls 3)
theorem row_yspu_3 : id_yspu.Row 8 17 3 3 := ⟨ck_yspu_30, ck_yspu_31, ck_yspu_32, ck_yspu_33, ck_yspu_34⟩
kcheck ck_yspu_40 : id_yspu.zl 8 17 (4, false) (0, false) (bls 3)
kcheck ck_yspu_41 : id_yspu.zl 8 17 (4, false) (1, false) (bls 3)
kcheck ck_yspu_42 : id_yspu.zl 8 17 (4, false) (1, true) (bls 3)
kcheck ck_yspu_43 : id_yspu.zl 8 17 (4, false) (2, false) (bls 3)
kcheck ck_yspu_44 : id_yspu.zl 8 17 (4, false) (2, true) (bls 3)
theorem row_yspu_4 : id_yspu.Row 8 17 3 4 := ⟨ck_yspu_40, ck_yspu_41, ck_yspu_42, ck_yspu_43, ck_yspu_44⟩
theorem z_yspu {R : Type*} [CommRing R] (x : Fin 7 → R) : id_yspu.ev x = 0 :=
  E.done (by norm_num) sz_yspu pc_yspu row_yspu_0 row_yspu_1 row_yspu_2 row_yspu_3 row_yspu_4 x
end Ring5
