import Ring.Chk
import Ring.PolysA
import Ring.PolysB
set_option Elab.async false
namespace Ring5
/-- identity `inv11` -/
noncomputable def id_inv11 : E := (.sub (.add (.add (.mul (.mul (.sub (.var 0) (.var 1)) (.sub (.var 0) (.var 1))) (.sub (.mul (.at GtpA 0 0) (.at NtpA 0 0)) (.mul (.at apA 0 0) (.at rpA 0 0)))) (.mul (.at GppA 0 0) (.at NppA 0 0))) (.mul (.at GpsA 0 0) (.at NpsA 0 0))) (.mul (.mul (.mul (.add (.add (.mul (.var 0) (.var 0)) (.mul (.sub (.var 2) (.con (2))) (.var 0))) (.con (1))) (.add (.sub (.mul (.mul (.var 3) (.var 3)) (.mul (.var 0) (.var 0))) (.mul (.sub (.add (.con (1)) (.mul (.var 3) (.var 3))) (.mul (.mul (.var 3) (.var 3)) (.var 2))) (.var 0))) (.con (1)))) (.mul (.add (.add (.mul (.var 1) (.var 1)) (.mul (.sub (.var 2) (.con (2))) (.var 1))) (.con (1))) (.add (.sub (.mul (.mul (.var 3) (.var 3)) (.mul (.var 1) (.var 1))) (.mul (.sub (.add (.con (1)) (.mul (.var 3) (.var 3))) (.mul (.mul (.var 3) (.var 3)) (.var 2))) (.var 1))) (.con (1))))) (.mul (.at XA 0 0) (.at XA 0 0))))
kcheck sz_inv11 : id_inv11.sz 9 17 3
kcheck pc_inv11 : id_inv11.pc
kcheck ck_inv11_00 : id_inv11.zl 9 17 (0, false) (0, false) (bls 3)
kcheck ck_inv11_01 : id_inv11.zl 9 17 (0, false) (1, false) (bls 3)
kcheck ck_inv11_02 : id_inv11.zl 9 17 (0, false) (1, true) (bls 3)
kcheck ck_inv11_03 : id_inv11.zl 9 17 (0, false) (2, false) (bls 3)
kcheck ck_inv11_04 : id_inv11.zl 9 17 (0, false) (2, true) (bls 3)
theorem row_inv11_0 : id_inv11.Row 9 17 3 0 := ⟨ck_inv11_00, ck_inv11_01, ck_inv11_02, ck_inv11_03, ck_inv11_04⟩
kcheck ck_inv11_10 : id_inv11.zl 9 17 (1, false) (0, false) (bls 3)
kcheck ck_inv11_11 : id_inv11.zl 9 17 (1, false) (1, false) (bls 3)
kcheck ck_inv11_12 : id_inv11.zl 9 17 (1, false) (1, true) (bls 3)
kcheck ck_inv11_13 : id_inv11.zl 9 17 (1, false) (2, false) (bls 3)
kcheck ck_inv11_14 : id_inv11.zl 9 17 (1, false) (2, true) (bls 3)
theorem row_inv11_1 : id_inv11.Row 9 17 3 1 := ⟨ck_inv11_10, ck_inv11_11, ck_inv11_12, ck_inv11_13, ck_inv11_14⟩
kcheck ck_inv11_20 : id_inv11.zl 9 17 (2, false) (0, false) (bls 3)
kcheck ck_inv11_21 : id_inv11.zl 9 17 (2, false) (1, false) (bls 3)
kcheck ck_inv11_22 : id_inv11.zl 9 17 (2, false) (1, true) (bls 3)
kcheck ck_inv11_23 : id_inv11.zl 9 17 (2, false) (2, false) (bls 3)
kcheck ck_inv11_24 : id_inv11.zl 9 17 (2, false) (2, true) (bls 3)
theorem row_inv11_2 : id_inv11.Row 9 17 3 2 := ⟨ck_inv11_20, ck_inv11_21, ck_inv11_22, ck_inv11_23, ck_inv11_24⟩
kcheck ck_inv11_30 : id_inv11.zl 9 17 (3, false) (0, false) (bls 3)
kcheck ck_inv11_31 : id_inv11.zl 9 17 (3, false) (1, false) (bls 3)
kcheck ck_inv11_32 : id_inv11.zl 9 17 (3, false) (1, true) (bls 3)
kcheck ck_inv11_33 : id_inv11.zl 9 17 (3, false) (2, false) (bls 3)
kcheck ck_inv11_34 : id_inv11.zl 9 17 (3, false) (2, true) (bls 3)
theorem row_inv11_3 : id_inv11.Row 9 17 3 3 := ⟨ck_inv11_30, ck_inv11_31, ck_inv11_32, ck_inv11_33, ck_inv11_34⟩
kcheck ck_inv11_40 : id_inv11.zl 9 17 (4, false) (0, false) (bls 3)
kcheck ck_inv11_41 : id_inv11.zl 9 17 (4, false) (1, false) (bls 3)
kcheck ck_inv11_42 : id_inv11.zl 9 17 (4, false) (1, true) (bls 3)
kcheck ck_inv11_43 : id_inv11.zl 9 17 (4, false) (2, false) (bls 3)
kcheck ck_inv11_44 : id_inv11.zl 9 17 (4, false) (2, true) (bls 3)
theorem row_inv11_4 : id_inv11.Row 9 17 3 4 := ⟨ck_inv11_40, ck_inv11_41, ck_inv11_42, ck_inv11_43, ck_inv11_44⟩
theorem z_inv11 {R : Type*} [CommRing R] (x : Fin 7 → R) : id_inv11.ev x = 0 :=
  E.done (by norm_num) sz_inv11 pc_inv11 row_inv11_0 row_inv11_1 row_inv11_2 row_inv11_3 row_inv11_4 x
end Ring5
