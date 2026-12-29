import Ring.Chk
import Ring.PolysA
import Ring.PolysB
set_option Elab.async false
namespace Ring5
/-- identity `max0u` -/
noncomputable def id_max0u : E := (.sub (.mul (.mul (.add (.add (.mul (.var 0) (.var 0)) (.mul (.sub (.var 2) (.con (2))) (.var 0))) (.con (1))) (.add (.sub (.mul (.mul (.var 3) (.var 3)) (.mul (.var 0) (.var 0))) (.mul (.sub (.add (.con (1)) (.mul (.var 3) (.var 3))) (.mul (.mul (.var 3) (.var 3)) (.var 2))) (.var 0))) (.con (1)))) (.sub (.sub (.mul (.sub (.var 0) (.var 1)) (.sub (.mul (.at XA 0 0) (.at btA 1 0)) (.mul (.at btA 0 0) (.at XA 1 0)))) (.mul (.at XA 0 0) (.at btA 0 0))) (.mul (.mul (.sub (.var 0) (.var 1)) (.sub (.var 0) (.var 1))) (.sub (.mul (.at apA 0 0) (.at asA 1 0)) (.mul (.at asA 0 0) (.at apA 1 0)))))) (.sub (.add (.mul (.at NttA 0 0) (.at atA 0 1)) (.mul (.mul (.sub (.var 0) (.var 1)) (.sub (.var 0) (.var 1))) (.add (.mul (.at NtpA 0 0) (.at apA 0 1)) (.mul (.at NtsA 0 0) (.at asA 0 1))))) (.mul (.at rtA 0 0) (.at XA 0 1))))
kcheck sz_max0u : id_max0u.sz 8 17 4
kcheck pc_max0u : id_max0u.pc
kcheck ck_max0u_00 : id_max0u.zl 8 17 (0, false) (0, false) (bls 4)
kcheck ck_max0u_01 : id_max0u.zl 8 17 (0, false) (1, false) (bls 4)
kcheck ck_max0u_02 : id_max0u.zl 8 17 (0, false) (1, true) (bls 4)
kcheck ck_max0u_03 : id_max0u.zl 8 17 (0, false) (2, false) (bls 4)
kcheck ck_max0u_04 : id_max0u.zl 8 17 (0, false) (2, true) (bls 4)
theorem row_max0u_0 : id_max0u.Row 8 17 4 0 := ⟨ck_max0u_00, ck_max0u_01, ck_max0u_02, ck_max0u_03, ck_max0u_04⟩
kcheck ck_max0u_10 : id_max0u.zl 8 17 (1, false) (0, false) (bls 4)
kcheck ck_max0u_11 : id_max0u.zl 8 17 (1, false) (1, false) (bls 4)
kcheck ck_max0u_12 : id_max0u.zl 8 17 (1, false) (1, true) (bls 4)
kcheck ck_max0u_13 : id_max0u.zl 8 17 (1, false) (2, false) (bls 4)
kcheck ck_max0u_14 : id_max0u.zl 8 17 (1, false) (2, true) (bls 4)
theorem row_max0u_1 : id_max0u.Row 8 17 4 1 := ⟨ck_max0u_10, ck_max0u_11, ck_max0u_12, ck_max0u_13, ck_max0u_14⟩
kcheck ck_max0u_20 : id_max0u.zl 8 17 (2, false) (0, false) (bls 4)
kcheck ck_max0u_21 : id_max0u.zl 8 17 (2, false) (1, false) (bls 4)
kcheck ck_max0u_22 : id_max0u.zl 8 17 (2, false) (1, true) (bls 4)
kcheck ck_max0u_23 : id_max0u.zl 8 17 (2, false) (2, false) (bls 4)
kcheck ck_max0u_24 : id_max0u.zl 8 17 (2, false) (2, true) (bls 4)
theorem row_max0u_2 : id_max0u.Row 8 17 4 2 := ⟨ck_max0u_20, ck_max0u_21, ck_max0u_22, ck_max0u_23, ck_max0u_24⟩
kcheck ck_max0u_30 : id_max0u.zl 8 17 (3, false) (0, false) (bls 4)
kcheck ck_max0u_31 : id_max0u.zl 8 17 (3, false) (1, false) (bls 4)
kcheck ck_max0u_32 : id_max0u.zl 8 17 (3, false) (1, true) (bls 4)
kcheck ck_max0u_33 : id_max0u.zl 8 17 (3, false) (2, false) (bls 4)
kcheck ck_max0u_34 : id_max0u.zl 8 17 (3, false) (2, true) (bls 4)
theorem row_max0u_3 : id_max0u.Row 8 17 4 3 := ⟨ck_max0u_30, ck_max0u_31, ck_max0u_32, ck_max0u_33, ck_max0u_34⟩
kcheck ck_max0u_40 : id_max0u.zl 8 17 (4, false) (0, false) (bls 4)
kcheck ck_max0u_41 : id_max0u.zl 8 17 (4, false) (1, false) (bls 4)
kcheck ck_max0u_42 : id_max0u.zl 8 17 (4, false) (1, true) (bls 4)
kcheck ck_max0u_43 : id_max0u.zl 8 17 (4, false) (2, false) (bls 4)
kcheck ck_max0u_44 : id_max0u.zl 8 17 (4, false) (2, true) (bls 4)
theorem row_max0u_4 : id_max0u.Row 8 17 4 4 := ⟨ck_max0u_40, ck_max0u_41, ck_max0u_42, ck_max0u_43, ck_max0u_44⟩
theorem z_max0u {R : Type*} [CommRing R] (x : Fin 7 → R) : id_max0u.ev x = 0 :=
  E.done (by norm_num) sz_max0u pc_max0u row_max0u_0 row_max0u_1 row_max0u_2 row_max0u_3 row_max0u_4 x
end Ring5
