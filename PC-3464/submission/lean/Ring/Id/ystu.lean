import Ring.Chk
import Ring.PolysA
import Ring.PolysB
set_option Elab.async false
namespace Ring5
/-- identity `ystu` -/
noncomputable def id_ystu : E := (.sub (.mul (.mul (.add (.add (.mul (.var 0) (.var 0)) (.mul (.sub (.var 2) (.con (2))) (.var 0))) (.con (1))) (.add (.sub (.mul (.mul (.var 3) (.var 3)) (.mul (.var 0) (.var 0))) (.mul (.sub (.add (.con (1)) (.mul (.var 3) (.var 3))) (.mul (.mul (.var 3) (.var 3)) (.var 2))) (.var 0))) (.con (1)))) (.sub (.sub (.mul (.sub (.var 0) (.var 1)) (.sub (.mul (.at XA 0 0) (.at ystA 1 0)) (.mul (.at ystA 0 0) (.at XA 1 0)))) (.mul (.con (2)) (.mul (.at XA 0 0) (.at ystA 0 0)))) (.mul (.sub (.var 0) (.var 1)) (.add (.mul (.sub (.var 0) (.var 1)) (.sub (.mul (.at btA 0 0) (.at asA 1 0)) (.mul (.at asA 0 0) (.at btA 1 0)))) (.mul (.at btA 0 0) (.at asA 0 0)))))) (.add (.add (.mul (.sub (.var 0) (.var 1)) (.sub (.mul (.at GtsA 0 0) (.at NttA 0 1)) (.mul (.at asA 0 0) (.at rtA 0 1)))) (.mul (.at GpsA 0 0) (.sub (.mul (.sub (.var 0) (.var 1)) (.at NtpA 0 1)) (.mul (.con (2)) (.at NtpA 0 0))))) (.mul (.at GssA 0 0) (.sub (.mul (.sub (.var 0) (.var 1)) (.at NtsA 0 1)) (.mul (.con (2)) (.at NtsA 0 0))))))
kcheck sz_ystu : id_ystu.sz 9 18 4
kcheck pc_ystu : id_ystu.pc
kcheck ck_ystu_00 : id_ystu.zl 9 18 (0, false) (0, false) (bls 4)
kcheck ck_ystu_01 : id_ystu.zl 9 18 (0, false) (1, false) (bls 4)
kcheck ck_ystu_02 : id_ystu.zl 9 18 (0, false) (1, true) (bls 4)
kcheck ck_ystu_03 : id_ystu.zl 9 18 (0, false) (2, false) (bls 4)
kcheck ck_ystu_04 : id_ystu.zl 9 18 (0, false) (2, true) (bls 4)
theorem row_ystu_0 : id_ystu.Row 9 18 4 0 := ⟨ck_ystu_00, ck_ystu_01, ck_ystu_02, ck_ystu_03, ck_ystu_04⟩
kcheck ck_ystu_10 : id_ystu.zl 9 18 (1, false) (0, false) (bls 4)
kcheck ck_ystu_11 : id_ystu.zl 9 18 (1, false) (1, false) (bls 4)
kcheck ck_ystu_12 : id_ystu.zl 9 18 (1, false) (1, true) (bls 4)
kcheck ck_ystu_13 : id_ystu.zl 9 18 (1, false) (2, false) (bls 4)
kcheck ck_ystu_14 : id_ystu.zl 9 18 (1, false) (2, true) (bls 4)
theorem row_ystu_1 : id_ystu.Row 9 18 4 1 := ⟨ck_ystu_10, ck_ystu_11, ck_ystu_12, ck_ystu_13, ck_ystu_14⟩
kcheck ck_ystu_20 : id_ystu.zl 9 18 (2, false) (0, false) (bls 4)
kcheck ck_ystu_21 : id_ystu.zl 9 18 (2, false) (1, false) (bls 4)
kcheck ck_ystu_22 : id_ystu.zl 9 18 (2, false) (1, true) (bls 4)
kcheck ck_ystu_23 : id_ystu.zl 9 18 (2, false) (2, false) (bls 4)
kcheck ck_ystu_24 : id_ystu.zl 9 18 (2, false) (2, true) (bls 4)
theorem row_ystu_2 : id_ystu.Row 9 18 4 2 := ⟨ck_ystu_20, ck_ystu_21, ck_ystu_22, ck_ystu_23, ck_ystu_24⟩
kcheck ck_ystu_30 : id_ystu.zl 9 18 (3, false) (0, false) (bls 4)
kcheck ck_ystu_31 : id_ystu.zl 9 18 (3, false) (1, false) (bls 4)
kcheck ck_ystu_32 : id_ystu.zl 9 18 (3, false) (1, true) (bls 4)
kcheck ck_ystu_33 : id_ystu.zl 9 18 (3, false) (2, false) (bls 4)
kcheck ck_ystu_34 : id_ystu.zl 9 18 (3, false) (2, true) (bls 4)
theorem row_ystu_3 : id_ystu.Row 9 18 4 3 := ⟨ck_ystu_30, ck_ystu_31, ck_ystu_32, ck_ystu_33, ck_ystu_34⟩
kcheck ck_ystu_40 : id_ystu.zl 9 18 (4, false) (0, false) (bls 4)
kcheck ck_ystu_41 : id_ystu.zl 9 18 (4, false) (1, false) (bls 4)
kcheck ck_ystu_42 : id_ystu.zl 9 18 (4, false) (1, true) (bls 4)
kcheck ck_ystu_43 : id_ystu.zl 9 18 (4, false) (2, false) (bls 4)
kcheck ck_ystu_44 : id_ystu.zl 9 18 (4, false) (2, true) (bls 4)
theorem row_ystu_4 : id_ystu.Row 9 18 4 4 := ⟨ck_ystu_40, ck_ystu_41, ck_ystu_42, ck_ystu_43, ck_ystu_44⟩
theorem z_ystu {R : Type*} [CommRing R] (x : Fin 7 → R) : id_ystu.ev x = 0 :=
  E.done (by norm_num) sz_ystu pc_ystu row_ystu_0 row_ystu_1 row_ystu_2 row_ystu_3 row_ystu_4 x
end Ring5
