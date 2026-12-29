import Ring.Units
import Ring.Id.inv01
import Ring.Id.inv02
import Ring.Id.inv00
import Ring.Id.inv11
import Ring.Id.inv12
import Ring.Id.inv10
import Ring.Id.inv21
import Ring.Id.inv22
import Ring.Id.inv20
import Ring.Id.r1
import Ring.Id.r2
import Ring.Id.r0
import Ring.Id.adj0
import Ring.Id.adj1
import Ring.Id.adj2
import Ring.Id.max1v
import Ring.Id.max2v
import Ring.Id.max0v
import Ring.Id.ytpv
import Ring.Id.ytsv
import Ring.Id.ypsv
import Ring.Id.yspv
import Ring.Id.yd1v
import Ring.Id.yptv
import Ring.Id.ystv
import Ring.Id.yd2v
import Ring.Id.max1u
import Ring.Id.max2u
import Ring.Id.max0u
import Ring.Id.ytpu
import Ring.Id.ytsu
import Ring.Id.ypsu
import Ring.Id.yspu
import Ring.Id.yd1u
import Ring.Id.yptu
import Ring.Id.ystu
import Ring.Id.yd2u
import Ring.Id.pt
import Ring.Id.be
import Ring.Id.Cuv
import Ring.Id.Ctl
import Ring.Id.Ctr
/-! Generated file: the identities in normalized variables. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 4000000
namespace Ring5
theorem idn_inv01 : id_inv01 = (.sub (.add (.add (.mul (.at GttA 0 0) (.at NtpA 0 0)) (.mul (.at GtpA 0 0) (.at NppA 0 0))) (.mul (.at GtsA 0 0) (.at NpsA 0 0))) (.mul (.at atA 0 0) (.at rpA 0 0))) := rfl
theorem idn_inv02 : id_inv02 = (.sub (.add (.add (.mul (.at GttA 0 0) (.at NtsA 0 0)) (.mul (.at GtpA 0 0) (.at NpsA 0 0))) (.mul (.at GtsA 0 0) (.at NssA 0 0))) (.mul (.at atA 0 0) (.at rsA 0 0))) := rfl
theorem idn_inv00 : id_inv00 = (.sub (.add (.sub (.mul (.at GttA 0 0) (.at NttA 0 0)) (.mul (.at atA 0 0) (.at rtA 0 0))) (.mul eS2 (.add (.mul (.at GtpA 0 0) (.at NtpA 0 0)) (.mul (.at GtsA 0 0) (.at NtsA 0 0))))) (.mul (.mul eGu eGv) (.mul (.at XA 0 0) (.at XA 0 0)))) := rfl
theorem idn_inv11 : id_inv11 = (.sub (.add (.add (.mul eS2 (.sub (.mul (.at GtpA 0 0) (.at NtpA 0 0)) (.mul (.at apA 0 0) (.at rpA 0 0)))) (.mul (.at GppA 0 0) (.at NppA 0 0))) (.mul (.at GpsA 0 0) (.at NpsA 0 0))) (.mul (.mul eGu eGv) (.mul (.at XA 0 0) (.at XA 0 0)))) := rfl
theorem idn_inv12 : id_inv12 = (.add (.add (.mul eS2 (.sub (.mul (.at GtpA 0 0) (.at NtsA 0 0)) (.mul (.at apA 0 0) (.at rsA 0 0)))) (.mul (.at GppA 0 0) (.at NpsA 0 0))) (.mul (.at GpsA 0 0) (.at NssA 0 0))) := rfl
theorem idn_inv10 : id_inv10 = (.add (.add (.sub (.mul (.at GtpA 0 0) (.at NttA 0 0)) (.mul (.at apA 0 0) (.at rtA 0 0))) (.mul (.at GppA 0 0) (.at NtpA 0 0))) (.mul (.at GpsA 0 0) (.at NtsA 0 0))) := rfl
theorem idn_inv21 : id_inv21 = (.add (.add (.mul eS2 (.sub (.mul (.at GtsA 0 0) (.at NtpA 0 0)) (.mul (.at asA 0 0) (.at rpA 0 0)))) (.mul (.at GpsA 0 0) (.at NppA 0 0))) (.mul (.at GssA 0 0) (.at NpsA 0 0))) := rfl
theorem idn_inv22 : id_inv22 = (.sub (.add (.add (.mul eS2 (.sub (.mul (.at GtsA 0 0) (.at NtsA 0 0)) (.mul (.at asA 0 0) (.at rsA 0 0)))) (.mul (.at GpsA 0 0) (.at NpsA 0 0))) (.mul (.at GssA 0 0) (.at NssA 0 0))) (.mul (.mul eGu eGv) (.mul (.at XA 0 0) (.at XA 0 0)))) := rfl
theorem idn_inv20 : id_inv20 = (.add (.add (.sub (.mul (.at GtsA 0 0) (.at NttA 0 0)) (.mul (.at asA 0 0) (.at rtA 0 0))) (.mul (.at GpsA 0 0) (.at NtpA 0 0))) (.mul (.at GssA 0 0) (.at NtsA 0 0))) := rfl
theorem idn_r1 : id_r1 = (.sub (.add (.add (.mul (.at NtpA 0 0) (.at atA 0 0)) (.mul (.at NppA 0 0) (.at apA 0 0))) (.mul (.at NpsA 0 0) (.at asA 0 0))) (.mul (.at XA 0 0) (.at rpA 0 0))) := rfl
theorem idn_r2 : id_r2 = (.sub (.add (.add (.mul (.at NtsA 0 0) (.at atA 0 0)) (.mul (.at NpsA 0 0) (.at apA 0 0))) (.mul (.at NssA 0 0) (.at asA 0 0))) (.mul (.at XA 0 0) (.at rsA 0 0))) := rfl
theorem idn_r0 : id_r0 = (.sub (.add (.mul (.at NttA 0 0) (.at atA 0 0)) (.mul eS2 (.add (.mul (.at NtpA 0 0) (.at apA 0 0)) (.mul (.at NtsA 0 0) (.at asA 0 0))))) (.mul (.at XA 0 0) (.at rtA 0 0))) := rfl
theorem idn_adj0 : id_adj0 = (.sub (.sub (.mul (.at NppA 0 0) (.at NssA 0 0)) (.mul (.at NpsA 0 0) (.at NpsA 0 0))) (.mul (.mul eGu eGv) (.sub (.mul (.at XA 0 0) (.at GttA 0 0)) (.mul (.at atA 0 0) (.at atA 0 0))))) := rfl
theorem idn_adj1 : id_adj1 = (.sub (.sub (.mul (.at NpsA 0 0) (.at NtsA 0 0)) (.mul (.at NtpA 0 0) (.at NssA 0 0))) (.mul (.mul eGu eGv) (.sub (.mul (.at XA 0 0) (.at GtpA 0 0)) (.mul (.at atA 0 0) (.at apA 0 0))))) := rfl
theorem idn_adj2 : id_adj2 = (.sub (.sub (.mul (.at NtpA 0 0) (.at NpsA 0 0)) (.mul (.at NtsA 0 0) (.at NppA 0 0))) (.mul (.mul eGu eGv) (.sub (.mul (.at XA 0 0) (.at GtsA 0 0)) (.mul (.at atA 0 0) (.at asA 0 0))))) := rfl
theorem idn_max1v : id_max1v = (.sub (.mul eGv (.add (.sub (.sub (.mul (.at XA 0 0) (.at bpA 0 1)) (.mul (.at bpA 0 0) (.at XA 0 1))) (.mul (.at asA 0 0) (.at atA 0 1))) (.mul (.at atA 0 0) (.at asA 0 1)))) (.sub (.add (.add (.mul (.at NtpA 0 0) (.at atA 1 0)) (.mul (.at NppA 0 0) (.at apA 1 0))) (.mul (.at NpsA 0 0) (.at asA 1 0))) (.mul (.at rpA 0 0) (.at XA 1 0)))) := rfl
theorem idn_max2v : id_max2v = (.sub (.mul eGv (.add (.sub (.sub (.mul (.at XA 0 0) (.at bsA 0 1)) (.mul (.at bsA 0 0) (.at XA 0 1))) (.mul (.at atA 0 0) (.at apA 0 1))) (.mul (.at apA 0 0) (.at atA 0 1)))) (.sub (.add (.add (.mul (.at NtsA 0 0) (.at atA 1 0)) (.mul (.at NpsA 0 0) (.at apA 1 0))) (.mul (.at NssA 0 0) (.at asA 1 0))) (.mul (.at rsA 0 0) (.at XA 1 0)))) := rfl
theorem idn_max0v : id_max0v = (.sub (.mul eGv (.sub (.sub (.mul eS (.sub (.mul (.at XA 0 0) (.at btA 0 1)) (.mul (.at btA 0 0) (.at XA 0 1)))) (.mul (.con (-1)) (.mul (.at XA 0 0) (.at btA 0 0)))) (.mul eS2 (.sub (.mul (.at apA 0 0) (.at asA 0 1)) (.mul (.at asA 0 0) (.at apA 0 1)))))) (.sub (.add (.mul (.at NttA 0 0) (.at atA 1 0)) (.mul eS2 (.add (.mul (.at NtpA 0 0) (.at apA 1 0)) (.mul (.at NtsA 0 0) (.at asA 1 0))))) (.mul (.at rtA 0 0) (.at XA 1 0)))) := rfl
theorem idn_ytpv : id_ytpv = (.sub (.mul eGv (.sub (.sub (.mul (.at XA 0 0) (.at ytpA 0 1)) (.mul (.at ytpA 0 0) (.at XA 0 1))) (.sub (.mul (.at bpA 0 0) (.at atA 0 1)) (.mul (.at atA 0 0) (.at bpA 0 1))))) (.sub (.add (.add (.mul (.at GttA 0 0) (.at NtpA 1 0)) (.mul (.at GtpA 0 0) (.at NppA 1 0))) (.mul (.at GtsA 0 0) (.at NpsA 1 0))) (.mul (.at atA 0 0) (.at rpA 1 0)))) := rfl
theorem idn_ytsv : id_ytsv = (.sub (.mul eGv (.sub (.sub (.mul (.at XA 0 0) (.at ytsA 0 1)) (.mul (.at ytsA 0 0) (.at XA 0 1))) (.sub (.mul (.at bsA 0 0) (.at atA 0 1)) (.mul (.at atA 0 0) (.at bsA 0 1))))) (.sub (.add (.add (.mul (.at GttA 0 0) (.at NtsA 1 0)) (.mul (.at GtpA 0 0) (.at NpsA 1 0))) (.mul (.at GtsA 0 0) (.at NssA 1 0))) (.mul (.at atA 0 0) (.at rsA 1 0)))) := rfl
theorem idn_ypsv : id_ypsv = (.sub (.mul eGv (.sub (.sub (.mul eS (.sub (.mul (.at XA 0 0) (.at ypsA 0 1)) (.mul (.at ypsA 0 0) (.at XA 0 1)))) (.mul (.con (-1)) (.mul (.at XA 0 0) (.at ypsA 0 0)))) (.mul eS2 (.sub (.mul (.at bsA 0 0) (.at apA 0 1)) (.mul (.at apA 0 0) (.at bsA 0 1)))))) (.add (.add (.mul eS2 (.sub (.mul (.at GtpA 0 0) (.at NtsA 1 0)) (.mul (.at apA 0 0) (.at rsA 1 0)))) (.mul (.at GppA 0 0) (.at NpsA 1 0))) (.mul (.at GpsA 0 0) (.at NssA 1 0)))) := rfl
theorem idn_yspv : id_yspv = (.sub (.mul eGv (.sub (.sub (.mul eS (.sub (.mul (.at XA 0 0) (.at yspA 0 1)) (.mul (.at yspA 0 0) (.at XA 0 1)))) (.mul (.con (-1)) (.mul (.at XA 0 0) (.at yspA 0 0)))) (.mul eS2 (.sub (.mul (.at bpA 0 0) (.at asA 0 1)) (.mul (.at asA 0 0) (.at bpA 0 1)))))) (.add (.add (.mul eS2 (.sub (.mul (.at GtsA 0 0) (.at NtpA 1 0)) (.mul (.at asA 0 0) (.at rpA 1 0)))) (.mul (.at GpsA 0 0) (.at NppA 1 0))) (.mul (.at GssA 0 0) (.at NpsA 1 0)))) := rfl
theorem idn_yd1v : id_yd1v = (.sub (.mul eGv (.sub (.sub (.mul eS (.sub (.mul (.at XA 0 0) (.at yd1A 0 1)) (.mul (.at yd1A 0 0) (.at XA 0 1)))) (.mul (.con (-1)) (.mul (.at XA 0 0) (.at yd1A 0 0)))) (.mul eS2 (.sub (.sub (.mul (.at bpA 0 0) (.at apA 0 1)) (.mul (.at apA 0 0) (.at bpA 0 1))) (.sub (.mul (.at bsA 0 0) (.at asA 0 1)) (.mul (.at asA 0 0) (.at bsA 0 1))))))) (.sub (.add (.mul eS2 (.add (.sub (.sub (.mul (.at GtpA 0 0) (.at NtpA 1 0)) (.mul (.at apA 0 0) (.at rpA 1 0))) (.mul (.at GtsA 0 0) (.at NtsA 1 0))) (.mul (.at asA 0 0) (.at rsA 1 0)))) (.mul (.at GppA 0 0) (.at NppA 1 0))) (.mul (.at GssA 0 0) (.at NssA 1 0)))) := rfl
theorem idn_yptv : id_yptv = (.sub (.mul eGv (.sub (.sub (.mul eS (.sub (.mul (.at XA 0 0) (.at yptA 0 1)) (.mul (.at yptA 0 0) (.at XA 0 1)))) (.mul (.con (-2)) (.mul (.at XA 0 0) (.at yptA 0 0)))) (.mul eS (.add (.mul eS (.sub (.mul (.at btA 0 0) (.at apA 0 1)) (.mul (.at apA 0 0) (.at btA 0 1)))) (.mul (.con (-1)) (.mul (.at btA 0 0) (.at apA 0 0))))))) (.add (.add (.mul eS (.sub (.mul (.at GtpA 0 0) (.at NttA 1 0)) (.mul (.at apA 0 0) (.at rtA 1 0)))) (.mul (.at GppA 0 0) (.sub (.mul eS (.at NtpA 1 0)) (.mul (.con (-2)) (.at NtpA 0 0))))) (.mul (.at GpsA 0 0) (.sub (.mul eS (.at NtsA 1 0)) (.mul (.con (-2)) (.at NtsA 0 0)))))) := rfl
theorem idn_ystv : id_ystv = (.sub (.mul eGv (.sub (.sub (.mul eS (.sub (.mul (.at XA 0 0) (.at ystA 0 1)) (.mul (.at ystA 0 0) (.at XA 0 1)))) (.mul (.con (-2)) (.mul (.at XA 0 0) (.at ystA 0 0)))) (.mul eS (.add (.mul eS (.sub (.mul (.at btA 0 0) (.at asA 0 1)) (.mul (.at asA 0 0) (.at btA 0 1)))) (.mul (.con (-1)) (.mul (.at btA 0 0) (.at asA 0 0))))))) (.add (.add (.mul eS (.sub (.mul (.at GtsA 0 0) (.at NttA 1 0)) (.mul (.at asA 0 0) (.at rtA 1 0)))) (.mul (.at GpsA 0 0) (.sub (.mul eS (.at NtpA 1 0)) (.mul (.con (-2)) (.at NtpA 0 0))))) (.mul (.at GssA 0 0) (.sub (.mul eS (.at NtsA 1 0)) (.mul (.con (-2)) (.at NtsA 0 0)))))) := rfl
theorem idn_yd2v : id_yd2v = (.sub (.sub (.mul eGv (.sub (.sub (.mul eS (.sub (.mul (.at XA 0 0) (.at yd2A 0 1)) (.mul (.at yd2A 0 0) (.at XA 0 1)))) (.mul (.con (-2)) (.mul (.at XA 0 0) (.at yd2A 0 0)))) (.mul eS (.sub (.add (.mul eS (.sub (.mul (.at btA 0 0) (.at atA 0 1)) (.mul (.at atA 0 0) (.at btA 0 1)))) (.mul (.con (-1)) (.mul (.at btA 0 0) (.at atA 0 0)))) (.mul eS2 (.sub (.mul (.at bpA 0 0) (.at apA 0 1)) (.mul (.at apA 0 0) (.at bpA 0 1)))))))) (.sub (.add (.mul eS (.sub (.mul (.at GttA 0 0) (.at NttA 1 0)) (.mul (.at atA 0 0) (.at rtA 1 0)))) (.mul eS2 (.add (.mul (.at GtpA 0 0) (.sub (.mul eS (.at NtpA 1 0)) (.mul (.con (-2)) (.at NtpA 0 0)))) (.mul (.at GtsA 0 0) (.sub (.mul eS (.at NtsA 1 0)) (.mul (.con (-2)) (.at NtsA 0 0))))))) (.mul eS (.add (.add (.mul eS2 (.sub (.mul (.at GtpA 0 0) (.at NtpA 1 0)) (.mul (.at apA 0 0) (.at rpA 1 0)))) (.mul (.at GppA 0 0) (.at NppA 1 0))) (.mul (.at GpsA 0 0) (.at NpsA 1 0)))))) (.mul (.con (-2)) (.mul (.mul eGu eGv) (.mul (.at XA 0 0) (.at XA 0 0))))) := rfl
theorem idn_max1u : id_max1u = (.sub (.mul eGu (.add (.sub (.sub (.mul (.at XA 0 0) (.at bpA 1 0)) (.mul (.at bpA 0 0) (.at XA 1 0))) (.mul (.at asA 0 0) (.at atA 1 0))) (.mul (.at atA 0 0) (.at asA 1 0)))) (.sub (.add (.add (.mul (.at NtpA 0 0) (.at atA 0 1)) (.mul (.at NppA 0 0) (.at apA 0 1))) (.mul (.at NpsA 0 0) (.at asA 0 1))) (.mul (.at rpA 0 0) (.at XA 0 1)))) := rfl
theorem idn_max2u : id_max2u = (.sub (.mul eGu (.add (.sub (.sub (.mul (.at XA 0 0) (.at bsA 1 0)) (.mul (.at bsA 0 0) (.at XA 1 0))) (.mul (.at atA 0 0) (.at apA 1 0))) (.mul (.at apA 0 0) (.at atA 1 0)))) (.sub (.add (.add (.mul (.at NtsA 0 0) (.at atA 0 1)) (.mul (.at NpsA 0 0) (.at apA 0 1))) (.mul (.at NssA 0 0) (.at asA 0 1))) (.mul (.at rsA 0 0) (.at XA 0 1)))) := rfl
theorem idn_max0u : id_max0u = (.sub (.mul eGu (.sub (.sub (.mul eS (.sub (.mul (.at XA 0 0) (.at btA 1 0)) (.mul (.at btA 0 0) (.at XA 1 0)))) (.mul (.at XA 0 0) (.at btA 0 0))) (.mul eS2 (.sub (.mul (.at apA 0 0) (.at asA 1 0)) (.mul (.at asA 0 0) (.at apA 1 0)))))) (.sub (.add (.mul (.at NttA 0 0) (.at atA 0 1)) (.mul eS2 (.add (.mul (.at NtpA 0 0) (.at apA 0 1)) (.mul (.at NtsA 0 0) (.at asA 0 1))))) (.mul (.at rtA 0 0) (.at XA 0 1)))) := rfl
theorem idn_ytpu : id_ytpu = (.sub (.mul eGu (.sub (.sub (.mul (.at XA 0 0) (.at ytpA 1 0)) (.mul (.at ytpA 0 0) (.at XA 1 0))) (.sub (.mul (.at bpA 0 0) (.at atA 1 0)) (.mul (.at atA 0 0) (.at bpA 1 0))))) (.sub (.add (.add (.mul (.at GttA 0 0) (.at NtpA 0 1)) (.mul (.at GtpA 0 0) (.at NppA 0 1))) (.mul (.at GtsA 0 0) (.at NpsA 0 1))) (.mul (.at atA 0 0) (.at rpA 0 1)))) := rfl
theorem idn_ytsu : id_ytsu = (.sub (.mul eGu (.sub (.sub (.mul (.at XA 0 0) (.at ytsA 1 0)) (.mul (.at ytsA 0 0) (.at XA 1 0))) (.sub (.mul (.at bsA 0 0) (.at atA 1 0)) (.mul (.at atA 0 0) (.at bsA 1 0))))) (.sub (.add (.add (.mul (.at GttA 0 0) (.at NtsA 0 1)) (.mul (.at GtpA 0 0) (.at NpsA 0 1))) (.mul (.at GtsA 0 0) (.at NssA 0 1))) (.mul (.at atA 0 0) (.at rsA 0 1)))) := rfl
theorem idn_ypsu : id_ypsu = (.sub (.mul eGu (.sub (.sub (.mul eS (.sub (.mul (.at XA 0 0) (.at ypsA 1 0)) (.mul (.at ypsA 0 0) (.at XA 1 0)))) (.mul (.at XA 0 0) (.at ypsA 0 0))) (.mul eS2 (.sub (.mul (.at bsA 0 0) (.at apA 1 0)) (.mul (.at apA 0 0) (.at bsA 1 0)))))) (.add (.add (.mul eS2 (.sub (.mul (.at GtpA 0 0) (.at NtsA 0 1)) (.mul (.at apA 0 0) (.at rsA 0 1)))) (.mul (.at GppA 0 0) (.at NpsA 0 1))) (.mul (.at GpsA 0 0) (.at NssA 0 1)))) := rfl
theorem idn_yspu : id_yspu = (.sub (.mul eGu (.sub (.sub (.mul eS (.sub (.mul (.at XA 0 0) (.at yspA 1 0)) (.mul (.at yspA 0 0) (.at XA 1 0)))) (.mul (.at XA 0 0) (.at yspA 0 0))) (.mul eS2 (.sub (.mul (.at bpA 0 0) (.at asA 1 0)) (.mul (.at asA 0 0) (.at bpA 1 0)))))) (.add (.add (.mul eS2 (.sub (.mul (.at GtsA 0 0) (.at NtpA 0 1)) (.mul (.at asA 0 0) (.at rpA 0 1)))) (.mul (.at GpsA 0 0) (.at NppA 0 1))) (.mul (.at GssA 0 0) (.at NpsA 0 1)))) := rfl
theorem idn_yd1u : id_yd1u = (.sub (.mul eGu (.sub (.sub (.mul eS (.sub (.mul (.at XA 0 0) (.at yd1A 1 0)) (.mul (.at yd1A 0 0) (.at XA 1 0)))) (.mul (.at XA 0 0) (.at yd1A 0 0))) (.mul eS2 (.sub (.sub (.mul (.at bpA 0 0) (.at apA 1 0)) (.mul (.at apA 0 0) (.at bpA 1 0))) (.sub (.mul (.at bsA 0 0) (.at asA 1 0)) (.mul (.at asA 0 0) (.at bsA 1 0))))))) (.sub (.add (.mul eS2 (.add (.sub (.sub (.mul (.at GtpA 0 0) (.at NtpA 0 1)) (.mul (.at apA 0 0) (.at rpA 0 1))) (.mul (.at GtsA 0 0) (.at NtsA 0 1))) (.mul (.at asA 0 0) (.at rsA 0 1)))) (.mul (.at GppA 0 0) (.at NppA 0 1))) (.mul (.at GssA 0 0) (.at NssA 0 1)))) := rfl
theorem idn_yptu : id_yptu = (.sub (.mul eGu (.sub (.sub (.mul eS (.sub (.mul (.at XA 0 0) (.at yptA 1 0)) (.mul (.at yptA 0 0) (.at XA 1 0)))) (.mul (.con (2)) (.mul (.at XA 0 0) (.at yptA 0 0)))) (.mul eS (.add (.mul eS (.sub (.mul (.at btA 0 0) (.at apA 1 0)) (.mul (.at apA 0 0) (.at btA 1 0)))) (.mul (.at btA 0 0) (.at apA 0 0)))))) (.add (.add (.mul eS (.sub (.mul (.at GtpA 0 0) (.at NttA 0 1)) (.mul (.at apA 0 0) (.at rtA 0 1)))) (.mul (.at GppA 0 0) (.sub (.mul eS (.at NtpA 0 1)) (.mul (.con (2)) (.at NtpA 0 0))))) (.mul (.at GpsA 0 0) (.sub (.mul eS (.at NtsA 0 1)) (.mul (.con (2)) (.at NtsA 0 0)))))) := rfl
theorem idn_ystu : id_ystu = (.sub (.mul eGu (.sub (.sub (.mul eS (.sub (.mul (.at XA 0 0) (.at ystA 1 0)) (.mul (.at ystA 0 0) (.at XA 1 0)))) (.mul (.con (2)) (.mul (.at XA 0 0) (.at ystA 0 0)))) (.mul eS (.add (.mul eS (.sub (.mul (.at btA 0 0) (.at asA 1 0)) (.mul (.at asA 0 0) (.at btA 1 0)))) (.mul (.at btA 0 0) (.at asA 0 0)))))) (.add (.add (.mul eS (.sub (.mul (.at GtsA 0 0) (.at NttA 0 1)) (.mul (.at asA 0 0) (.at rtA 0 1)))) (.mul (.at GpsA 0 0) (.sub (.mul eS (.at NtpA 0 1)) (.mul (.con (2)) (.at NtpA 0 0))))) (.mul (.at GssA 0 0) (.sub (.mul eS (.at NtsA 0 1)) (.mul (.con (2)) (.at NtsA 0 0)))))) := rfl
theorem idn_yd2u : id_yd2u = (.sub (.sub (.mul eGu (.sub (.sub (.mul eS (.sub (.mul (.at XA 0 0) (.at yd2A 1 0)) (.mul (.at yd2A 0 0) (.at XA 1 0)))) (.mul (.con (2)) (.mul (.at XA 0 0) (.at yd2A 0 0)))) (.mul eS (.sub (.add (.mul eS (.sub (.mul (.at btA 0 0) (.at atA 1 0)) (.mul (.at atA 0 0) (.at btA 1 0)))) (.mul (.at btA 0 0) (.at atA 0 0))) (.mul eS2 (.sub (.mul (.at bpA 0 0) (.at apA 1 0)) (.mul (.at apA 0 0) (.at bpA 1 0)))))))) (.sub (.add (.mul eS (.sub (.mul (.at GttA 0 0) (.at NttA 0 1)) (.mul (.at atA 0 0) (.at rtA 0 1)))) (.mul eS2 (.add (.mul (.at GtpA 0 0) (.sub (.mul eS (.at NtpA 0 1)) (.mul (.con (2)) (.at NtpA 0 0)))) (.mul (.at GtsA 0 0) (.sub (.mul eS (.at NtsA 0 1)) (.mul (.con (2)) (.at NtsA 0 0))))))) (.mul eS (.add (.add (.mul eS2 (.sub (.mul (.at GtpA 0 0) (.at NtpA 0 1)) (.mul (.at apA 0 0) (.at rpA 0 1)))) (.mul (.at GppA 0 0) (.at NppA 0 1))) (.mul (.at GpsA 0 0) (.at NpsA 0 1)))))) (.mul (.con (2)) (.mul (.mul eGu eGv) (.mul (.at XA 0 0) (.at XA 0 0))))) := rfl
theorem idn_pt : id_pt = (.sub (.add (.mul (.at atA 0 0) (.at rtA 0 0)) (.mul eS2 (.add (.mul (.at apA 0 0) (.at rpA 0 0)) (.mul (.at asA 0 0) (.at rsA 0 0))))) (.mul (.at XA 0 0) (.at ptA 0 0))) := rfl
theorem idn_be : id_be = (.sub (.add (.mul (.at atA 0 0) (.at btA 0 0)) (.mul eS (.add (.mul (.at apA 0 0) (.at bpA 0 0)) (.mul (.at asA 0 0) (.at bsA 0 0))))) (.mul (.at XA 0 0) (.at beA 0 0))) := rfl
theorem idn_Cuv : id_Cuv = (.add (.add (.add (.add (.add (.sub (.sub (.mul (.mul (.con (4)) eS2) (.mul eGv (.sub (.add (.mul (.sub (.mul eS (.at btA 0 1)) (.mul (.con (-1)) (.at btA 0 0))) (.at atA 0 1)) (.mul eS2 (.add (.mul (.at bpA 0 1) (.at apA 0 1)) (.mul (.at bsA 0 1) (.at asA 0 1))))) (.mul (.at XA 0 1) (.sub (.mul eS (.at beA 0 1)) (.mul (.con (-1)) (.at beA 0 0))))))) (.mul eS2 (.mul (.at XA 0 1) (.at ptA 1 0)))) (.add (.add (.add (.add (.mul eS2 (.mul (.at GttA 0 1) (.at NttA 1 0))) (.mul (.mul (.con (2)) (.mul eS2 eS)) (.add (.mul (.at GtpA 0 1) (.add (.mul eS (.at NtpA 1 0)) (.mul (.con (2)) (.at NtpA 0 0)))) (.mul (.at GtsA 0 1) (.add (.mul eS (.at NtsA 1 0)) (.mul (.con (2)) (.at NtsA 0 0))))))) (.mul (.sub (.mul eS (.at GppA 0 1)) (.mul (.con (-2)) (.at GppA 0 0))) (.add (.mul eS (.at NppA 1 0)) (.mul (.con (2)) (.at NppA 0 0))))) (.mul (.sub (.mul eS (.at GssA 0 1)) (.mul (.con (-2)) (.at GssA 0 0))) (.add (.mul eS (.at NssA 1 0)) (.mul (.con (2)) (.at NssA 0 0))))) (.mul (.con (2)) (.mul (.sub (.mul eS (.at GpsA 0 1)) (.mul (.con (-2)) (.at GpsA 0 0))) (.add (.mul eS (.at NpsA 1 0)) (.mul (.con (2)) (.at NpsA 0 0))))))) (.mul (.mul (.con (2)) eS) (.add (.mul eS (.mul (.at rtA 1 0) (.at atA 0 1))) (.mul eS2 (.add (.mul (.add (.mul eS (.at rpA 1 0)) (.mul (.con (2)) (.at rpA 0 0))) (.at apA 0 1)) (.mul (.add (.mul eS (.at rsA 1 0)) (.mul (.con (2)) (.at rsA 0 0))) (.at asA 0 1))))))) (.mul (.mul eS2 (.mul eGu1 eGv)) (.mul (.at XA 0 0) (.at XA 0 1)))) (.mul (.con (3)) (.mul (.mul eS2 (.mul eGu eGv)) (.mul (.at XA 1 0) (.at XA 0 1))))) (.mul (.con (8)) (.mul (.mul eS (.mul eGu eGv)) (.mul (.at XA 0 0) (.at XA 0 1))))) (.mul (.add (.add (.mul eS2 (.mul eGu1 eGv1)) (.mul (.con (2)) (.mul eS (.add (.mul eGu1 eGv) (.mul eGu eGv1))))) (.mul (.con (8)) (.mul eGu eGv))) (.mul (.at XA 0 0) (.at XA 0 0)))) := rfl
theorem idn_Ctl : id_Ctl = (.add (.add (.mul (.con (4)) (.mul (.mul eS2 (.mul eGu eGv)) (.add (.sub (.add (.mul (.sub (.mul eS (.at btA 0 1)) (.mul (.con (-1)) (.at btA 0 0))) (.at atA 1 0)) (.mul eS2 (.add (.mul (.at bpA 0 1) (.at apA 1 0)) (.mul (.at bsA 0 1) (.at asA 1 0))))) (.mul (.at XA 1 0) (.sub (.mul eS (.at beA 0 1)) (.mul (.con (-1)) (.at beA 0 0))))) (.sub (.add (.mul (.sub (.mul eS (.at btA 1 0)) (.at btA 0 0)) (.at atA 0 1)) (.mul eS2 (.add (.mul (.at bpA 1 0) (.at apA 0 1)) (.mul (.at bsA 1 0) (.at asA 0 1))))) (.mul (.at XA 0 1) (.sub (.mul eS (.at beA 1 0)) (.at beA 0 0))))))) (.add (.mul eGu (.sub (.sub (.mul (.con (2)) (.mul eS (.add (.mul eS (.mul (.at rtA 1 0) (.at atA 1 0))) (.mul eS2 (.add (.mul (.add (.mul eS (.at rpA 1 0)) (.mul (.con (2)) (.at rpA 0 0))) (.at apA 1 0)) (.mul (.add (.mul eS (.at rsA 1 0)) (.mul (.con (2)) (.at rsA 0 0))) (.at asA 1 0))))))) (.mul eS2 (.mul (.at XA 1 0) (.at ptA 1 0)))) (.add (.add (.add (.add (.mul eS2 (.mul (.at GttA 1 0) (.at NttA 1 0))) (.mul (.mul (.con (2)) (.mul eS2 eS)) (.add (.mul (.at GtpA 1 0) (.add (.mul eS (.at NtpA 1 0)) (.mul (.con (2)) (.at NtpA 0 0)))) (.mul (.at GtsA 1 0) (.add (.mul eS (.at NtsA 1 0)) (.mul (.con (2)) (.at NtsA 0 0))))))) (.mul (.sub (.mul eS (.at GppA 1 0)) (.mul (.con (2)) (.at GppA 0 0))) (.add (.mul eS (.at NppA 1 0)) (.mul (.con (2)) (.at NppA 0 0))))) (.mul (.sub (.mul eS (.at GssA 1 0)) (.mul (.con (2)) (.at GssA 0 0))) (.add (.mul eS (.at NssA 1 0)) (.mul (.con (2)) (.at NssA 0 0))))) (.mul (.con (2)) (.mul (.sub (.mul eS (.at GpsA 1 0)) (.mul (.con (2)) (.at GpsA 0 0))) (.add (.mul eS (.at NpsA 1 0)) (.mul (.con (2)) (.at NpsA 0 0)))))))) (.mul (.mul eGu eGv) (.add (.add (.mul (.sub (.sub (.mul (.con (2)) (.mul eS2 eGu2)) (.mul (.con (8)) eGu)) (.mul (.con (4)) (.mul eS eGu1))) (.mul (.at XA 0 0) (.at XA 0 0))) (.mul (.add (.mul eS2 eGu1) (.mul (.con (8)) (.mul eS eGu))) (.mul (.at XA 0 0) (.at XA 1 0)))) (.mul (.mul (.con (3)) (.mul eS2 eGu)) (.mul (.at XA 1 0) (.at XA 1 0))))))) (.add (.mul eGv (.sub (.sub (.mul (.con (2)) (.mul eS (.add (.mul eS (.mul (.at rtA 0 1) (.at atA 0 1))) (.mul eS2 (.add (.mul (.add (.mul eS (.at rpA 0 1)) (.mul (.con (-2)) (.at rpA 0 0))) (.at apA 0 1)) (.mul (.add (.mul eS (.at rsA 0 1)) (.mul (.con (-2)) (.at rsA 0 0))) (.at asA 0 1))))))) (.mul eS2 (.mul (.at XA 0 1) (.at ptA 0 1)))) (.add (.add (.add (.add (.mul eS2 (.mul (.at GttA 0 1) (.at NttA 0 1))) (.mul (.mul (.con (2)) (.mul eS2 eS)) (.add (.mul (.at GtpA 0 1) (.add (.mul eS (.at NtpA 0 1)) (.mul (.con (-2)) (.at NtpA 0 0)))) (.mul (.at GtsA 0 1) (.add (.mul eS (.at NtsA 0 1)) (.mul (.con (-2)) (.at NtsA 0 0))))))) (.mul (.sub (.mul eS (.at GppA 0 1)) (.mul (.con (-2)) (.at GppA 0 0))) (.add (.mul eS (.at NppA 0 1)) (.mul (.con (-2)) (.at NppA 0 0))))) (.mul (.sub (.mul eS (.at GssA 0 1)) (.mul (.con (-2)) (.at GssA 0 0))) (.add (.mul eS (.at NssA 0 1)) (.mul (.con (-2)) (.at NssA 0 0))))) (.mul (.con (2)) (.mul (.sub (.mul eS (.at GpsA 0 1)) (.mul (.con (-2)) (.at GpsA 0 0))) (.add (.mul eS (.at NpsA 0 1)) (.mul (.con (-2)) (.at NpsA 0 0)))))))) (.mul (.mul eGu eGv) (.add (.add (.mul (.sub (.sub (.mul (.con (2)) (.mul eS2 eGv2)) (.mul (.con (8)) eGv)) (.mul (.con (-4)) (.mul eS eGv1))) (.mul (.at XA 0 0) (.at XA 0 0))) (.mul (.add (.mul eS2 eGv1) (.mul (.con (-8)) (.mul eS eGv))) (.mul (.at XA 0 0) (.at XA 0 1)))) (.mul (.mul (.con (3)) (.mul eS2 eGv)) (.mul (.at XA 0 1) (.at XA 0 1))))))) := rfl
theorem idn_Ctr : id_Ctr = (.sub (.add (.mul eGu (.sub (.sub (.mul (.con (2)) (.mul eS (.add (.mul eS (.mul (.at rtA 1 0) (.at atA 1 0))) (.mul eS2 (.add (.mul (.add (.mul eS (.at rpA 1 0)) (.mul (.con (2)) (.at rpA 0 0))) (.at apA 1 0)) (.mul (.add (.mul eS (.at rsA 1 0)) (.mul (.con (2)) (.at rsA 0 0))) (.at asA 1 0))))))) (.mul eS2 (.mul (.at XA 1 0) (.at ptA 1 0)))) (.add (.add (.add (.add (.mul eS2 (.mul (.at GttA 1 0) (.at NttA 1 0))) (.mul (.mul (.con (2)) (.mul eS2 eS)) (.add (.mul (.at GtpA 1 0) (.add (.mul eS (.at NtpA 1 0)) (.mul (.con (2)) (.at NtpA 0 0)))) (.mul (.at GtsA 1 0) (.add (.mul eS (.at NtsA 1 0)) (.mul (.con (2)) (.at NtsA 0 0))))))) (.mul (.sub (.mul eS (.at GppA 1 0)) (.mul (.con (2)) (.at GppA 0 0))) (.add (.mul eS (.at NppA 1 0)) (.mul (.con (2)) (.at NppA 0 0))))) (.mul (.sub (.mul eS (.at GssA 1 0)) (.mul (.con (2)) (.at GssA 0 0))) (.add (.mul eS (.at NssA 1 0)) (.mul (.con (2)) (.at NssA 0 0))))) (.mul (.con (2)) (.mul (.sub (.mul eS (.at GpsA 1 0)) (.mul (.con (2)) (.at GpsA 0 0))) (.add (.mul eS (.at NpsA 1 0)) (.mul (.con (2)) (.at NpsA 0 0)))))))) (.mul (.mul eGu eGv) (.add (.sub (.add (.mul (.sub (.add (.mul (.con (2)) (.mul eS2 eGu2)) (.mul (.con (16)) eGu)) (.mul (.con (12)) (.mul eS eGu1))) (.mul (.at XA 0 0) (.at XA 0 0))) (.mul (.mul (.con (5)) (.mul eS2 eGu1)) (.mul (.at XA 0 0) (.at XA 1 0)))) (.mul (.mul eS2 eGu) (.mul (.at XA 1 0) (.at XA 1 0)))) (.mul (.mul (.con (4)) (.mul eS2 eGu)) (.mul (.at XA 0 0) (.at XA 2 0)))))) (.add (.mul eGv (.sub (.sub (.mul (.con (2)) (.mul eS (.add (.mul eS (.mul (.at rtA 0 1) (.at atA 0 1))) (.mul eS2 (.add (.mul (.add (.mul eS (.at rpA 0 1)) (.mul (.con (-2)) (.at rpA 0 0))) (.at apA 0 1)) (.mul (.add (.mul eS (.at rsA 0 1)) (.mul (.con (-2)) (.at rsA 0 0))) (.at asA 0 1))))))) (.mul eS2 (.mul (.at XA 0 1) (.at ptA 0 1)))) (.add (.add (.add (.add (.mul eS2 (.mul (.at GttA 0 1) (.at NttA 0 1))) (.mul (.mul (.con (2)) (.mul eS2 eS)) (.add (.mul (.at GtpA 0 1) (.add (.mul eS (.at NtpA 0 1)) (.mul (.con (-2)) (.at NtpA 0 0)))) (.mul (.at GtsA 0 1) (.add (.mul eS (.at NtsA 0 1)) (.mul (.con (-2)) (.at NtsA 0 0))))))) (.mul (.sub (.mul eS (.at GppA 0 1)) (.mul (.con (-2)) (.at GppA 0 0))) (.add (.mul eS (.at NppA 0 1)) (.mul (.con (-2)) (.at NppA 0 0))))) (.mul (.sub (.mul eS (.at GssA 0 1)) (.mul (.con (-2)) (.at GssA 0 0))) (.add (.mul eS (.at NssA 0 1)) (.mul (.con (-2)) (.at NssA 0 0))))) (.mul (.con (2)) (.mul (.sub (.mul eS (.at GpsA 0 1)) (.mul (.con (-2)) (.at GpsA 0 0))) (.add (.mul eS (.at NpsA 0 1)) (.mul (.con (-2)) (.at NpsA 0 0)))))))) (.mul (.mul eGu eGv) (.add (.sub (.add (.mul (.sub (.add (.mul (.con (2)) (.mul eS2 eGv2)) (.mul (.con (16)) eGv)) (.mul (.con (-12)) (.mul eS eGv1))) (.mul (.at XA 0 0) (.at XA 0 0))) (.mul (.mul (.con (5)) (.mul eS2 eGv1)) (.mul (.at XA 0 0) (.at XA 0 1)))) (.mul (.mul eS2 eGv) (.mul (.at XA 0 1) (.at XA 0 1)))) (.mul (.mul (.con (4)) (.mul eS2 eGv)) (.mul (.at XA 0 0) (.at XA 0 2))))))) := rfl
namespace Sm
namespace Un
variable {Ω : Set (ℝ × ℝ)} {hΩ : IsOpen Ω} (U : Un hΩ)
theorem f_inv01 : (((((U.X * (U.p GttA 0 0 * U.Xi)) * (U.gu * U.gv * U.X * (U.p NtpA 0 0 * (U.gui * U.gvi * U.Xi)))) + ((U.X * (U.p GtpA 0 0 * U.Xi)) * (U.gu * U.gv * U.X * (U.p NppA 0 0 * (U.gui * U.gvi * U.Xi))))) + ((U.X * (U.p GtsA 0 0 * U.Xi)) * (U.gu * U.gv * U.X * (U.p NpsA 0 0 * (U.gui * U.gvi * U.Xi))))) - ((U.X * (U.p atA 0 0 * U.Xi)) * (U.gu * U.gv * U.X * (U.p rpA 0 0 * (U.gui * U.gvi * U.Xi))))) = 0 := by
  have h := z_inv01 U.x
  rw [idn_inv01] at h
  simp only [E.ev, Int.cast_ofNat, Int.cast_neg, Int.cast_one, Int.cast_zero, U.pev, U.eX, U.es, U.es2, U.egu, U.egv, U.egu1, U.egv1, U.egu2, U.egv2] at h
  simp only [U.cX, U.cg, U.cs2, U.cs, U.cy]
  try simp only [← U.eX, U.pu0, U.pu1, U.pv0, U.pv1]
  try simp only [U.eX]
  linear_combination h
theorem f_inv02 : (((((U.X * (U.p GttA 0 0 * U.Xi)) * (U.gu * U.gv * U.X * (U.p NtsA 0 0 * (U.gui * U.gvi * U.Xi)))) + ((U.X * (U.p GtpA 0 0 * U.Xi)) * (U.gu * U.gv * U.X * (U.p NpsA 0 0 * (U.gui * U.gvi * U.Xi))))) + ((U.X * (U.p GtsA 0 0 * U.Xi)) * (U.gu * U.gv * U.X * (U.p NssA 0 0 * (U.gui * U.gvi * U.Xi))))) - ((U.X * (U.p atA 0 0 * U.Xi)) * (U.gu * U.gv * U.X * (U.p rsA 0 0 * (U.gui * U.gvi * U.Xi))))) = 0 := by
  have h := z_inv02 U.x
  rw [idn_inv02] at h
  simp only [E.ev, Int.cast_ofNat, Int.cast_neg, Int.cast_one, Int.cast_zero, U.pev, U.eX, U.es, U.es2, U.egu, U.egv, U.egu1, U.egv1, U.egu2, U.egv2] at h
  simp only [U.cX, U.cg, U.cs2, U.cs, U.cy]
  try simp only [← U.eX, U.pu0, U.pu1, U.pv0, U.pv1]
  try simp only [U.eX]
  linear_combination h
theorem f_inv00 : (((((U.X * (U.p GttA 0 0 * U.Xi)) * (U.gu * U.gv * U.X * (U.p NttA 0 0 * (U.gui * U.gvi * U.Xi)))) - ((U.X * (U.p atA 0 0 * U.Xi)) * (U.gu * U.gv * U.X * (U.p rtA 0 0 * (U.gui * U.gvi * U.Xi))))) + ((U.s ^ 2) * (((U.X * (U.p GtpA 0 0 * U.Xi)) * (U.gu * U.gv * U.X * (U.p NtpA 0 0 * (U.gui * U.gvi * U.Xi)))) + ((U.X * (U.p GtsA 0 0 * U.Xi)) * (U.gu * U.gv * U.X * (U.p NtsA 0 0 * (U.gui * U.gvi * U.Xi))))))) - ((U.gu * U.gv) * (U.X * U.X))) = 0 := by
  have h := z_inv00 U.x
  rw [idn_inv00] at h
  simp only [E.ev, Int.cast_ofNat, Int.cast_neg, Int.cast_one, Int.cast_zero, U.pev, U.eX, U.es, U.es2, U.egu, U.egv, U.egu1, U.egv1, U.egu2, U.egv2] at h
  simp only [U.cX, U.cg, U.cs2, U.cs, U.cy]
  try simp only [← U.eX, U.pu0, U.pu1, U.pv0, U.pv1]
  try simp only [U.eX]
  linear_combination h
theorem f_inv11 : (((((U.s ^ 2) * (((U.X * (U.p GtpA 0 0 * U.Xi)) * (U.gu * U.gv * U.X * (U.p NtpA 0 0 * (U.gui * U.gvi * U.Xi)))) - ((U.X * (U.p apA 0 0 * U.Xi)) * (U.gu * U.gv * U.X * (U.p rpA 0 0 * (U.gui * U.gvi * U.Xi)))))) + ((U.s * U.s * U.X * (U.p GppA 0 0 * (U.si * U.si * U.Xi))) * (U.gu * U.gv * U.X * (U.p NppA 0 0 * (U.gui * U.gvi * U.Xi))))) + ((U.s * U.s * U.X * (U.p GpsA 0 0 * (U.si * U.si * U.Xi))) * (U.gu * U.gv * U.X * (U.p NpsA 0 0 * (U.gui * U.gvi * U.Xi))))) - ((U.gu * U.gv) * (U.X * U.X))) = 0 := by
  have h := z_inv11 U.x
  rw [idn_inv11] at h
  simp only [E.ev, Int.cast_ofNat, Int.cast_neg, Int.cast_one, Int.cast_zero, U.pev, U.eX, U.es, U.es2, U.egu, U.egv, U.egu1, U.egv1, U.egu2, U.egv2] at h
  simp only [U.cX, U.cg, U.cs2, U.cs, U.cy]
  try simp only [← U.eX, U.pu0, U.pu1, U.pv0, U.pv1]
  try simp only [U.eX]
  linear_combination h
theorem f_inv12 : (((((U.s ^ 2) * (((U.X * (U.p GtpA 0 0 * U.Xi)) * (U.gu * U.gv * U.X * (U.p NtsA 0 0 * (U.gui * U.gvi * U.Xi)))) - ((U.X * (U.p apA 0 0 * U.Xi)) * (U.gu * U.gv * U.X * (U.p rsA 0 0 * (U.gui * U.gvi * U.Xi)))))) + ((U.s * U.s * U.X * (U.p GppA 0 0 * (U.si * U.si * U.Xi))) * (U.gu * U.gv * U.X * (U.p NpsA 0 0 * (U.gui * U.gvi * U.Xi))))) + ((U.s * U.s * U.X * (U.p GpsA 0 0 * (U.si * U.si * U.Xi))) * (U.gu * U.gv * U.X * (U.p NssA 0 0 * (U.gui * U.gvi * U.Xi))))) - 0) = 0 := by
  have h := z_inv12 U.x
  rw [idn_inv12] at h
  simp only [E.ev, Int.cast_ofNat, Int.cast_neg, Int.cast_one, Int.cast_zero, U.pev, U.eX, U.es, U.es2, U.egu, U.egv, U.egu1, U.egv1, U.egu2, U.egv2] at h
  simp only [U.cX, U.cg, U.cs2, U.cs, U.cy]
  try simp only [← U.eX, U.pu0, U.pu1, U.pv0, U.pv1]
  try simp only [U.eX]
  linear_combination h
theorem f_inv10 : (((((U.X * (U.p GtpA 0 0 * U.Xi)) * (U.gu * U.gv * U.X * (U.p NttA 0 0 * (U.gui * U.gvi * U.Xi)))) - ((U.X * (U.p apA 0 0 * U.Xi)) * (U.gu * U.gv * U.X * (U.p rtA 0 0 * (U.gui * U.gvi * U.Xi))))) + ((U.s * U.s * U.X * (U.p GppA 0 0 * (U.si * U.si * U.Xi))) * (U.gu * U.gv * U.X * (U.p NtpA 0 0 * (U.gui * U.gvi * U.Xi))))) + ((U.s * U.s * U.X * (U.p GpsA 0 0 * (U.si * U.si * U.Xi))) * (U.gu * U.gv * U.X * (U.p NtsA 0 0 * (U.gui * U.gvi * U.Xi))))) = 0 := by
  have h := z_inv10 U.x
  rw [idn_inv10] at h
  simp only [E.ev, Int.cast_ofNat, Int.cast_neg, Int.cast_one, Int.cast_zero, U.pev, U.eX, U.es, U.es2, U.egu, U.egv, U.egu1, U.egv1, U.egu2, U.egv2] at h
  simp only [U.cX, U.cg, U.cs2, U.cs, U.cy]
  try simp only [← U.eX, U.pu0, U.pu1, U.pv0, U.pv1]
  try simp only [U.eX]
  linear_combination h
theorem f_inv21 : (((((U.s ^ 2) * (((U.X * (U.p GtsA 0 0 * U.Xi)) * (U.gu * U.gv * U.X * (U.p NtpA 0 0 * (U.gui * U.gvi * U.Xi)))) - ((U.X * (U.p asA 0 0 * U.Xi)) * (U.gu * U.gv * U.X * (U.p rpA 0 0 * (U.gui * U.gvi * U.Xi)))))) + ((U.s * U.s * U.X * (U.p GpsA 0 0 * (U.si * U.si * U.Xi))) * (U.gu * U.gv * U.X * (U.p NppA 0 0 * (U.gui * U.gvi * U.Xi))))) + ((U.s * U.s * U.X * (U.p GssA 0 0 * (U.si * U.si * U.Xi))) * (U.gu * U.gv * U.X * (U.p NpsA 0 0 * (U.gui * U.gvi * U.Xi))))) - 0) = 0 := by
  have h := z_inv21 U.x
  rw [idn_inv21] at h
  simp only [E.ev, Int.cast_ofNat, Int.cast_neg, Int.cast_one, Int.cast_zero, U.pev, U.eX, U.es, U.es2, U.egu, U.egv, U.egu1, U.egv1, U.egu2, U.egv2] at h
  simp only [U.cX, U.cg, U.cs2, U.cs, U.cy]
  try simp only [← U.eX, U.pu0, U.pu1, U.pv0, U.pv1]
  try simp only [U.eX]
  linear_combination h
theorem f_inv22 : (((((U.s ^ 2) * (((U.X * (U.p GtsA 0 0 * U.Xi)) * (U.gu * U.gv * U.X * (U.p NtsA 0 0 * (U.gui * U.gvi * U.Xi)))) - ((U.X * (U.p asA 0 0 * U.Xi)) * (U.gu * U.gv * U.X * (U.p rsA 0 0 * (U.gui * U.gvi * U.Xi)))))) + ((U.s * U.s * U.X * (U.p GpsA 0 0 * (U.si * U.si * U.Xi))) * (U.gu * U.gv * U.X * (U.p NpsA 0 0 * (U.gui * U.gvi * U.Xi))))) + ((U.s * U.s * U.X * (U.p GssA 0 0 * (U.si * U.si * U.Xi))) * (U.gu * U.gv * U.X * (U.p NssA 0 0 * (U.gui * U.gvi * U.Xi))))) - ((U.gu * U.gv) * (U.X * U.X))) = 0 := by
  have h := z_inv22 U.x
  rw [idn_inv22] at h
  simp only [E.ev, Int.cast_ofNat, Int.cast_neg, Int.cast_one, Int.cast_zero, U.pev, U.eX, U.es, U.es2, U.egu, U.egv, U.egu1, U.egv1, U.egu2, U.egv2] at h
  simp only [U.cX, U.cg, U.cs2, U.cs, U.cy]
  try simp only [← U.eX, U.pu0, U.pu1, U.pv0, U.pv1]
  try simp only [U.eX]
  linear_combination h
theorem f_inv20 : (((((U.X * (U.p GtsA 0 0 * U.Xi)) * (U.gu * U.gv * U.X * (U.p NttA 0 0 * (U.gui * U.gvi * U.Xi)))) - ((U.X * (U.p asA 0 0 * U.Xi)) * (U.gu * U.gv * U.X * (U.p rtA 0 0 * (U.gui * U.gvi * U.Xi))))) + ((U.s * U.s * U.X * (U.p GpsA 0 0 * (U.si * U.si * U.Xi))) * (U.gu * U.gv * U.X * (U.p NtpA 0 0 * (U.gui * U.gvi * U.Xi))))) + ((U.s * U.s * U.X * (U.p GssA 0 0 * (U.si * U.si * U.Xi))) * (U.gu * U.gv * U.X * (U.p NtsA 0 0 * (U.gui * U.gvi * U.Xi))))) = 0 := by
  have h := z_inv20 U.x
  rw [idn_inv20] at h
  simp only [E.ev, Int.cast_ofNat, Int.cast_neg, Int.cast_one, Int.cast_zero, U.pev, U.eX, U.es, U.es2, U.egu, U.egv, U.egu1, U.egv1, U.egu2, U.egv2] at h
  simp only [U.cX, U.cg, U.cs2, U.cs, U.cy]
  try simp only [← U.eX, U.pu0, U.pu1, U.pv0, U.pv1]
  try simp only [U.eX]
  linear_combination h
theorem f_r1 : (((((U.gu * U.gv * U.X * (U.p NtpA 0 0 * (U.gui * U.gvi * U.Xi))) * (U.X * (U.p atA 0 0 * U.Xi))) + ((U.gu * U.gv * U.X * (U.p NppA 0 0 * (U.gui * U.gvi * U.Xi))) * (U.X * (U.p apA 0 0 * U.Xi)))) + ((U.gu * U.gv * U.X * (U.p NpsA 0 0 * (U.gui * U.gvi * U.Xi))) * (U.X * (U.p asA 0 0 * U.Xi)))) - (U.X * (U.gu * U.gv * U.X * (U.p rpA 0 0 * (U.gui * U.gvi * U.Xi))))) = 0 := by
  have h := z_r1 U.x
  rw [idn_r1] at h
  simp only [E.ev, Int.cast_ofNat, Int.cast_neg, Int.cast_one, Int.cast_zero, U.pev, U.eX, U.es, U.es2, U.egu, U.egv, U.egu1, U.egv1, U.egu2, U.egv2] at h
  simp only [U.cX, U.cg, U.cs2, U.cs, U.cy]
  try simp only [← U.eX, U.pu0, U.pu1, U.pv0, U.pv1]
  try simp only [U.eX]
  linear_combination h
theorem f_r2 : (((((U.gu * U.gv * U.X * (U.p NtsA 0 0 * (U.gui * U.gvi * U.Xi))) * (U.X * (U.p atA 0 0 * U.Xi))) + ((U.gu * U.gv * U.X * (U.p NpsA 0 0 * (U.gui * U.gvi * U.Xi))) * (U.X * (U.p apA 0 0 * U.Xi)))) + ((U.gu * U.gv * U.X * (U.p NssA 0 0 * (U.gui * U.gvi * U.Xi))) * (U.X * (U.p asA 0 0 * U.Xi)))) - (U.X * (U.gu * U.gv * U.X * (U.p rsA 0 0 * (U.gui * U.gvi * U.Xi))))) = 0 := by
  have h := z_r2 U.x
  rw [idn_r2] at h
  simp only [E.ev, Int.cast_ofNat, Int.cast_neg, Int.cast_one, Int.cast_zero, U.pev, U.eX, U.es, U.es2, U.egu, U.egv, U.egu1, U.egv1, U.egu2, U.egv2] at h
  simp only [U.cX, U.cg, U.cs2, U.cs, U.cy]
  try simp only [← U.eX, U.pu0, U.pu1, U.pv0, U.pv1]
  try simp only [U.eX]
  linear_combination h
theorem f_r0 : ((((U.gu * U.gv * U.X * (U.p NttA 0 0 * (U.gui * U.gvi * U.Xi))) * (U.X * (U.p atA 0 0 * U.Xi))) + ((U.s ^ 2) * (((U.gu * U.gv * U.X * (U.p NtpA 0 0 * (U.gui * U.gvi * U.Xi))) * (U.X * (U.p apA 0 0 * U.Xi))) + ((U.gu * U.gv * U.X * (U.p NtsA 0 0 * (U.gui * U.gvi * U.Xi))) * (U.X * (U.p asA 0 0 * U.Xi)))))) - (U.X * (U.gu * U.gv * U.X * (U.p rtA 0 0 * (U.gui * U.gvi * U.Xi))))) = 0 := by
  have h := z_r0 U.x
  rw [idn_r0] at h
  simp only [E.ev, Int.cast_ofNat, Int.cast_neg, Int.cast_one, Int.cast_zero, U.pev, U.eX, U.es, U.es2, U.egu, U.egv, U.egu1, U.egv1, U.egu2, U.egv2] at h
  simp only [U.cX, U.cg, U.cs2, U.cs, U.cy]
  try simp only [← U.eX, U.pu0, U.pu1, U.pv0, U.pv1]
  try simp only [U.eX]
  linear_combination h
theorem f_adj0 : ((((U.gu * U.gv * U.X * (U.p NppA 0 0 * (U.gui * U.gvi * U.Xi))) * (U.gu * U.gv * U.X * (U.p NssA 0 0 * (U.gui * U.gvi * U.Xi)))) - ((U.gu * U.gv * U.X * (U.p NpsA 0 0 * (U.gui * U.gvi * U.Xi))) * (U.gu * U.gv * U.X * (U.p NpsA 0 0 * (U.gui * U.gvi * U.Xi))))) - ((U.gu * U.gv) * ((U.X * (U.X * (U.p GttA 0 0 * U.Xi))) - ((U.X * (U.p atA 0 0 * U.Xi)) * (U.X * (U.p atA 0 0 * U.Xi)))))) = 0 := by
  have h := z_adj0 U.x
  rw [idn_adj0] at h
  simp only [E.ev, Int.cast_ofNat, Int.cast_neg, Int.cast_one, Int.cast_zero, U.pev, U.eX, U.es, U.es2, U.egu, U.egv, U.egu1, U.egv1, U.egu2, U.egv2] at h
  simp only [U.cX, U.cg, U.cs2, U.cs, U.cy]
  try simp only [← U.eX, U.pu0, U.pu1, U.pv0, U.pv1]
  try simp only [U.eX]
  linear_combination h
theorem f_adj1 : ((((U.gu * U.gv * U.X * (U.p NpsA 0 0 * (U.gui * U.gvi * U.Xi))) * (U.gu * U.gv * U.X * (U.p NtsA 0 0 * (U.gui * U.gvi * U.Xi)))) - ((U.gu * U.gv * U.X * (U.p NtpA 0 0 * (U.gui * U.gvi * U.Xi))) * (U.gu * U.gv * U.X * (U.p NssA 0 0 * (U.gui * U.gvi * U.Xi))))) - ((U.gu * U.gv) * ((U.X * (U.X * (U.p GtpA 0 0 * U.Xi))) - ((U.X * (U.p atA 0 0 * U.Xi)) * (U.X * (U.p apA 0 0 * U.Xi)))))) = 0 := by
  have h := z_adj1 U.x
  rw [idn_adj1] at h
  simp only [E.ev, Int.cast_ofNat, Int.cast_neg, Int.cast_one, Int.cast_zero, U.pev, U.eX, U.es, U.es2, U.egu, U.egv, U.egu1, U.egv1, U.egu2, U.egv2] at h
  simp only [U.cX, U.cg, U.cs2, U.cs, U.cy]
  try simp only [← U.eX, U.pu0, U.pu1, U.pv0, U.pv1]
  try simp only [U.eX]
  linear_combination h
theorem f_adj2 : ((((U.gu * U.gv * U.X * (U.p NtpA 0 0 * (U.gui * U.gvi * U.Xi))) * (U.gu * U.gv * U.X * (U.p NpsA 0 0 * (U.gui * U.gvi * U.Xi)))) - ((U.gu * U.gv * U.X * (U.p NtsA 0 0 * (U.gui * U.gvi * U.Xi))) * (U.gu * U.gv * U.X * (U.p NppA 0 0 * (U.gui * U.gvi * U.Xi))))) - ((U.gu * U.gv) * ((U.X * (U.X * (U.p GtsA 0 0 * U.Xi))) - ((U.X * (U.p atA 0 0 * U.Xi)) * (U.X * (U.p asA 0 0 * U.Xi)))))) = 0 := by
  have h := z_adj2 U.x
  rw [idn_adj2] at h
  simp only [E.ev, Int.cast_ofNat, Int.cast_neg, Int.cast_one, Int.cast_zero, U.pev, U.eX, U.es, U.es2, U.egu, U.egv, U.egu1, U.egv1, U.egu2, U.egv2] at h
  simp only [U.cX, U.cg, U.cs2, U.cs, U.cy]
  try simp only [← U.eX, U.pu0, U.pu1, U.pv0, U.pv1]
  try simp only [U.eX]
  linear_combination h
theorem f_max1v : ((U.gv * ((((U.X * (dk hΩ 1 (U.X * (U.p bpA 0 0 * U.Xi)))) - ((U.X * (U.p bpA 0 0 * U.Xi)) * (dk hΩ 1 U.X))) - ((U.X * (U.p asA 0 0 * U.Xi)) * (dk hΩ 1 (U.X * (U.p atA 0 0 * U.Xi))))) + ((U.X * (U.p atA 0 0 * U.Xi)) * (dk hΩ 1 (U.X * (U.p asA 0 0 * U.Xi)))))) - (((((U.gu * U.gv * U.X * (U.p NtpA 0 0 * (U.gui * U.gvi * U.Xi))) * (dk hΩ 0 (U.X * (U.p atA 0 0 * U.Xi)))) + ((U.gu * U.gv * U.X * (U.p NppA 0 0 * (U.gui * U.gvi * U.Xi))) * (dk hΩ 0 (U.X * (U.p apA 0 0 * U.Xi))))) + ((U.gu * U.gv * U.X * (U.p NpsA 0 0 * (U.gui * U.gvi * U.Xi))) * (dk hΩ 0 (U.X * (U.p asA 0 0 * U.Xi))))) - ((U.gu * U.gv * U.X * (U.p rpA 0 0 * (U.gui * U.gvi * U.Xi))) * (dk hΩ 0 U.X)))) = 0 := by
  have h := z_max1v U.x
  rw [idn_max1v] at h
  simp only [E.ev, Int.cast_ofNat, Int.cast_neg, Int.cast_one, Int.cast_zero, U.pev, U.eX, U.es, U.es2, U.egu, U.egv, U.egu1, U.egv1, U.egu2, U.egv2] at h
  simp only [U.cX, U.cg, U.cs2, U.cs, U.cy]
  try simp only [← U.eX, U.pu0, U.pu1, U.pv0, U.pv1]
  try simp only [U.eX]
  linear_combination h
theorem f_max2v : ((U.gv * ((((U.X * (dk hΩ 1 (U.X * (U.p bsA 0 0 * U.Xi)))) - ((U.X * (U.p bsA 0 0 * U.Xi)) * (dk hΩ 1 U.X))) - ((U.X * (U.p atA 0 0 * U.Xi)) * (dk hΩ 1 (U.X * (U.p apA 0 0 * U.Xi))))) + ((U.X * (U.p apA 0 0 * U.Xi)) * (dk hΩ 1 (U.X * (U.p atA 0 0 * U.Xi)))))) - (((((U.gu * U.gv * U.X * (U.p NtsA 0 0 * (U.gui * U.gvi * U.Xi))) * (dk hΩ 0 (U.X * (U.p atA 0 0 * U.Xi)))) + ((U.gu * U.gv * U.X * (U.p NpsA 0 0 * (U.gui * U.gvi * U.Xi))) * (dk hΩ 0 (U.X * (U.p apA 0 0 * U.Xi))))) + ((U.gu * U.gv * U.X * (U.p NssA 0 0 * (U.gui * U.gvi * U.Xi))) * (dk hΩ 0 (U.X * (U.p asA 0 0 * U.Xi))))) - ((U.gu * U.gv * U.X * (U.p rsA 0 0 * (U.gui * U.gvi * U.Xi))) * (dk hΩ 0 U.X)))) = 0 := by
  have h := z_max2v U.x
  rw [idn_max2v] at h
  simp only [E.ev, Int.cast_ofNat, Int.cast_neg, Int.cast_one, Int.cast_zero, U.pev, U.eX, U.es, U.es2, U.egu, U.egv, U.egu1, U.egv1, U.egu2, U.egv2] at h
  simp only [U.cX, U.cg, U.cs2, U.cs, U.cy]
  try simp only [← U.eX, U.pu0, U.pu1, U.pv0, U.pv1]
  try simp only [U.eX]
  linear_combination h
theorem f_max0v : ((U.gv * (((U.s * ((U.X * (dk hΩ 1 (U.X * U.s * (U.p btA 0 0 * (U.Xi * U.si))))) - ((U.X * U.s * (U.p btA 0 0 * (U.Xi * U.si))) * (dk hΩ 1 U.X)))) - ((-1) * (U.X * (U.X * U.s * (U.p btA 0 0 * (U.Xi * U.si)))))) - ((U.s ^ 2) * (((U.X * (U.p apA 0 0 * U.Xi)) * (dk hΩ 1 (U.X * (U.p asA 0 0 * U.Xi)))) - ((U.X * (U.p asA 0 0 * U.Xi)) * (dk hΩ 1 (U.X * (U.p apA 0 0 * U.Xi)))))))) - ((((U.gu * U.gv * U.X * (U.p NttA 0 0 * (U.gui * U.gvi * U.Xi))) * (dk hΩ 0 (U.X * (U.p atA 0 0 * U.Xi)))) + ((U.s ^ 2) * (((U.gu * U.gv * U.X * (U.p NtpA 0 0 * (U.gui * U.gvi * U.Xi))) * (dk hΩ 0 (U.X * (U.p apA 0 0 * U.Xi)))) + ((U.gu * U.gv * U.X * (U.p NtsA 0 0 * (U.gui * U.gvi * U.Xi))) * (dk hΩ 0 (U.X * (U.p asA 0 0 * U.Xi))))))) - ((U.gu * U.gv * U.X * (U.p rtA 0 0 * (U.gui * U.gvi * U.Xi))) * (dk hΩ 0 U.X)))) = 0 := by
  have h := z_max0v U.x
  rw [idn_max0v] at h
  simp only [E.ev, Int.cast_ofNat, Int.cast_neg, Int.cast_one, Int.cast_zero, U.pev, U.eX, U.es, U.es2, U.egu, U.egv, U.egu1, U.egv1, U.egu2, U.egv2] at h
  simp only [U.cX, U.cg, U.cs2, U.cs, U.cy]
  try simp only [← U.eX, U.pu0, U.pu1, U.pv0, U.pv1]
  try simp only [U.eX]
  linear_combination h
theorem f_ytpv : ((U.gv * (((U.X * (dk hΩ 1 (U.X * (U.p ytpA 0 0 * U.Xi)))) - ((U.X * (U.p ytpA 0 0 * U.Xi)) * (dk hΩ 1 U.X))) - (((U.X * (U.p bpA 0 0 * U.Xi)) * (dk hΩ 1 (U.X * (U.p atA 0 0 * U.Xi)))) - ((U.X * (U.p atA 0 0 * U.Xi)) * (dk hΩ 1 (U.X * (U.p bpA 0 0 * U.Xi))))))) - (((((U.X * (U.p GttA 0 0 * U.Xi)) * (dk hΩ 0 (U.gu * U.gv * U.X * (U.p NtpA 0 0 * (U.gui * U.gvi * U.Xi))))) + ((U.X * (U.p GtpA 0 0 * U.Xi)) * (dk hΩ 0 (U.gu * U.gv * U.X * (U.p NppA 0 0 * (U.gui * U.gvi * U.Xi)))))) + ((U.X * (U.p GtsA 0 0 * U.Xi)) * (dk hΩ 0 (U.gu * U.gv * U.X * (U.p NpsA 0 0 * (U.gui * U.gvi * U.Xi)))))) - ((U.X * (U.p atA 0 0 * U.Xi)) * (dk hΩ 0 (U.gu * U.gv * U.X * (U.p rpA 0 0 * (U.gui * U.gvi * U.Xi))))))) = 0 := by
  have h := z_ytpv U.x
  rw [idn_ytpv] at h
  simp only [E.ev, Int.cast_ofNat, Int.cast_neg, Int.cast_one, Int.cast_zero, U.pev, U.eX, U.es, U.es2, U.egu, U.egv, U.egu1, U.egv1, U.egu2, U.egv2] at h
  simp only [U.cX, U.cg, U.cs2, U.cs, U.cy]
  try simp only [← U.eX, U.pu0, U.pu1, U.pv0, U.pv1]
  try simp only [U.eX]
  linear_combination h
theorem f_ytsv : ((U.gv * (((U.X * (dk hΩ 1 (U.X * (U.p ytsA 0 0 * U.Xi)))) - ((U.X * (U.p ytsA 0 0 * U.Xi)) * (dk hΩ 1 U.X))) - (((U.X * (U.p bsA 0 0 * U.Xi)) * (dk hΩ 1 (U.X * (U.p atA 0 0 * U.Xi)))) - ((U.X * (U.p atA 0 0 * U.Xi)) * (dk hΩ 1 (U.X * (U.p bsA 0 0 * U.Xi))))))) - (((((U.X * (U.p GttA 0 0 * U.Xi)) * (dk hΩ 0 (U.gu * U.gv * U.X * (U.p NtsA 0 0 * (U.gui * U.gvi * U.Xi))))) + ((U.X * (U.p GtpA 0 0 * U.Xi)) * (dk hΩ 0 (U.gu * U.gv * U.X * (U.p NpsA 0 0 * (U.gui * U.gvi * U.Xi)))))) + ((U.X * (U.p GtsA 0 0 * U.Xi)) * (dk hΩ 0 (U.gu * U.gv * U.X * (U.p NssA 0 0 * (U.gui * U.gvi * U.Xi)))))) - ((U.X * (U.p atA 0 0 * U.Xi)) * (dk hΩ 0 (U.gu * U.gv * U.X * (U.p rsA 0 0 * (U.gui * U.gvi * U.Xi))))))) = 0 := by
  have h := z_ytsv U.x
  rw [idn_ytsv] at h
  simp only [E.ev, Int.cast_ofNat, Int.cast_neg, Int.cast_one, Int.cast_zero, U.pev, U.eX, U.es, U.es2, U.egu, U.egv, U.egu1, U.egv1, U.egu2, U.egv2] at h
  simp only [U.cX, U.cg, U.cs2, U.cs, U.cy]
  try simp only [← U.eX, U.pu0, U.pu1, U.pv0, U.pv1]
  try simp only [U.eX]
  linear_combination h
theorem f_ypsv : ((U.gv * (((U.s * ((U.X * (dk hΩ 1 (U.X * U.s * (U.p ypsA 0 0 * (U.Xi * U.si))))) - ((U.X * U.s * (U.p ypsA 0 0 * (U.Xi * U.si))) * (dk hΩ 1 U.X)))) - ((-1) * (U.X * (U.X * U.s * (U.p ypsA 0 0 * (U.Xi * U.si)))))) - ((U.s ^ 2) * (((U.X * (U.p bsA 0 0 * U.Xi)) * (dk hΩ 1 (U.X * (U.p apA 0 0 * U.Xi)))) - ((U.X * (U.p apA 0 0 * U.Xi)) * (dk hΩ 1 (U.X * (U.p bsA 0 0 * U.Xi)))))))) - ((((U.s ^ 2) * (((U.X * (U.p GtpA 0 0 * U.Xi)) * (dk hΩ 0 (U.gu * U.gv * U.X * (U.p NtsA 0 0 * (U.gui * U.gvi * U.Xi))))) - ((U.X * (U.p apA 0 0 * U.Xi)) * (dk hΩ 0 (U.gu * U.gv * U.X * (U.p rsA 0 0 * (U.gui * U.gvi * U.Xi))))))) + ((U.s * U.s * U.X * (U.p GppA 0 0 * (U.si * U.si * U.Xi))) * (dk hΩ 0 (U.gu * U.gv * U.X * (U.p NpsA 0 0 * (U.gui * U.gvi * U.Xi)))))) + ((U.s * U.s * U.X * (U.p GpsA 0 0 * (U.si * U.si * U.Xi))) * (dk hΩ 0 (U.gu * U.gv * U.X * (U.p NssA 0 0 * (U.gui * U.gvi * U.Xi))))))) = 0 := by
  have h := z_ypsv U.x
  rw [idn_ypsv] at h
  simp only [E.ev, Int.cast_ofNat, Int.cast_neg, Int.cast_one, Int.cast_zero, U.pev, U.eX, U.es, U.es2, U.egu, U.egv, U.egu1, U.egv1, U.egu2, U.egv2] at h
  simp only [U.cX, U.cg, U.cs2, U.cs, U.cy]
  try simp only [← U.eX, U.pu0, U.pu1, U.pv0, U.pv1]
  try simp only [U.eX]
  linear_combination h
theorem f_yspv : ((U.gv * (((U.s * ((U.X * (dk hΩ 1 (U.X * U.s * (U.p yspA 0 0 * (U.Xi * U.si))))) - ((U.X * U.s * (U.p yspA 0 0 * (U.Xi * U.si))) * (dk hΩ 1 U.X)))) - ((-1) * (U.X * (U.X * U.s * (U.p yspA 0 0 * (U.Xi * U.si)))))) - ((U.s ^ 2) * (((U.X * (U.p bpA 0 0 * U.Xi)) * (dk hΩ 1 (U.X * (U.p asA 0 0 * U.Xi)))) - ((U.X * (U.p asA 0 0 * U.Xi)) * (dk hΩ 1 (U.X * (U.p bpA 0 0 * U.Xi)))))))) - ((((U.s ^ 2) * (((U.X * (U.p GtsA 0 0 * U.Xi)) * (dk hΩ 0 (U.gu * U.gv * U.X * (U.p NtpA 0 0 * (U.gui * U.gvi * U.Xi))))) - ((U.X * (U.p asA 0 0 * U.Xi)) * (dk hΩ 0 (U.gu * U.gv * U.X * (U.p rpA 0 0 * (U.gui * U.gvi * U.Xi))))))) + ((U.s * U.s * U.X * (U.p GpsA 0 0 * (U.si * U.si * U.Xi))) * (dk hΩ 0 (U.gu * U.gv * U.X * (U.p NppA 0 0 * (U.gui * U.gvi * U.Xi)))))) + ((U.s * U.s * U.X * (U.p GssA 0 0 * (U.si * U.si * U.Xi))) * (dk hΩ 0 (U.gu * U.gv * U.X * (U.p NpsA 0 0 * (U.gui * U.gvi * U.Xi))))))) = 0 := by
  have h := z_yspv U.x
  rw [idn_yspv] at h
  simp only [E.ev, Int.cast_ofNat, Int.cast_neg, Int.cast_one, Int.cast_zero, U.pev, U.eX, U.es, U.es2, U.egu, U.egv, U.egu1, U.egv1, U.egu2, U.egv2] at h
  simp only [U.cX, U.cg, U.cs2, U.cs, U.cy]
  try simp only [← U.eX, U.pu0, U.pu1, U.pv0, U.pv1]
  try simp only [U.eX]
  linear_combination h
theorem f_yd1v : ((U.gv * (((U.s * ((U.X * (dk hΩ 1 (U.X * U.s * (U.p yd1A 0 0 * (U.Xi * U.si))))) - ((U.X * U.s * (U.p yd1A 0 0 * (U.Xi * U.si))) * (dk hΩ 1 U.X)))) - ((-1) * (U.X * (U.X * U.s * (U.p yd1A 0 0 * (U.Xi * U.si)))))) - ((U.s ^ 2) * ((((U.X * (U.p bpA 0 0 * U.Xi)) * (dk hΩ 1 (U.X * (U.p apA 0 0 * U.Xi)))) - ((U.X * (U.p apA 0 0 * U.Xi)) * (dk hΩ 1 (U.X * (U.p bpA 0 0 * U.Xi))))) - (((U.X * (U.p bsA 0 0 * U.Xi)) * (dk hΩ 1 (U.X * (U.p asA 0 0 * U.Xi)))) - ((U.X * (U.p asA 0 0 * U.Xi)) * (dk hΩ 1 (U.X * (U.p bsA 0 0 * U.Xi))))))))) - ((((U.s ^ 2) * (((((U.X * (U.p GtpA 0 0 * U.Xi)) * (dk hΩ 0 (U.gu * U.gv * U.X * (U.p NtpA 0 0 * (U.gui * U.gvi * U.Xi))))) - ((U.X * (U.p apA 0 0 * U.Xi)) * (dk hΩ 0 (U.gu * U.gv * U.X * (U.p rpA 0 0 * (U.gui * U.gvi * U.Xi)))))) - ((U.X * (U.p GtsA 0 0 * U.Xi)) * (dk hΩ 0 (U.gu * U.gv * U.X * (U.p NtsA 0 0 * (U.gui * U.gvi * U.Xi)))))) + ((U.X * (U.p asA 0 0 * U.Xi)) * (dk hΩ 0 (U.gu * U.gv * U.X * (U.p rsA 0 0 * (U.gui * U.gvi * U.Xi))))))) + ((U.s * U.s * U.X * (U.p GppA 0 0 * (U.si * U.si * U.Xi))) * (dk hΩ 0 (U.gu * U.gv * U.X * (U.p NppA 0 0 * (U.gui * U.gvi * U.Xi)))))) - ((U.s * U.s * U.X * (U.p GssA 0 0 * (U.si * U.si * U.Xi))) * (dk hΩ 0 (U.gu * U.gv * U.X * (U.p NssA 0 0 * (U.gui * U.gvi * U.Xi))))))) = 0 := by
  have h := z_yd1v U.x
  rw [idn_yd1v] at h
  simp only [E.ev, Int.cast_ofNat, Int.cast_neg, Int.cast_one, Int.cast_zero, U.pev, U.eX, U.es, U.es2, U.egu, U.egv, U.egu1, U.egv1, U.egu2, U.egv2] at h
  simp only [U.cX, U.cg, U.cs2, U.cs, U.cy]
  try simp only [← U.eX, U.pu0, U.pu1, U.pv0, U.pv1]
  try simp only [U.eX]
  linear_combination h
theorem f_yptv : ((U.gv * (((U.s * ((U.X * (dk hΩ 1 (U.X * (U.s * U.s) * (U.p yptA 0 0 * (U.Xi * U.si * U.si))))) - ((U.X * (U.s * U.s) * (U.p yptA 0 0 * (U.Xi * U.si * U.si))) * (dk hΩ 1 U.X)))) - ((-2) * (U.X * (U.X * (U.s * U.s) * (U.p yptA 0 0 * (U.Xi * U.si * U.si)))))) - (U.s * ((U.s * (((U.X * U.s * (U.p btA 0 0 * (U.Xi * U.si))) * (dk hΩ 1 (U.X * (U.p apA 0 0 * U.Xi)))) - ((U.X * (U.p apA 0 0 * U.Xi)) * (dk hΩ 1 (U.X * U.s * (U.p btA 0 0 * (U.Xi * U.si))))))) + ((-1) * ((U.X * U.s * (U.p btA 0 0 * (U.Xi * U.si))) * (U.X * (U.p apA 0 0 * U.Xi)))))))) - (((U.s * (((U.X * (U.p GtpA 0 0 * U.Xi)) * (dk hΩ 0 (U.gu * U.gv * U.X * (U.p NttA 0 0 * (U.gui * U.gvi * U.Xi))))) - ((U.X * (U.p apA 0 0 * U.Xi)) * (dk hΩ 0 (U.gu * U.gv * U.X * (U.p rtA 0 0 * (U.gui * U.gvi * U.Xi))))))) + ((U.s * U.s * U.X * (U.p GppA 0 0 * (U.si * U.si * U.Xi))) * ((U.s * (dk hΩ 0 (U.gu * U.gv * U.X * (U.p NtpA 0 0 * (U.gui * U.gvi * U.Xi))))) - ((-2) * (U.gu * U.gv * U.X * (U.p NtpA 0 0 * (U.gui * U.gvi * U.Xi))))))) + ((U.s * U.s * U.X * (U.p GpsA 0 0 * (U.si * U.si * U.Xi))) * ((U.s * (dk hΩ 0 (U.gu * U.gv * U.X * (U.p NtsA 0 0 * (U.gui * U.gvi * U.Xi))))) - ((-2) * (U.gu * U.gv * U.X * (U.p NtsA 0 0 * (U.gui * U.gvi * U.Xi)))))))) = 0 := by
  have h := z_yptv U.x
  rw [idn_yptv] at h
  simp only [E.ev, Int.cast_ofNat, Int.cast_neg, Int.cast_one, Int.cast_zero, U.pev, U.eX, U.es, U.es2, U.egu, U.egv, U.egu1, U.egv1, U.egu2, U.egv2] at h
  simp only [U.cX, U.cg, U.cs2, U.cs, U.cy]
  try simp only [← U.eX, U.pu0, U.pu1, U.pv0, U.pv1]
  try simp only [U.eX]
  linear_combination h
theorem f_ystv : ((U.gv * (((U.s * ((U.X * (dk hΩ 1 (U.X * (U.s * U.s) * (U.p ystA 0 0 * (U.Xi * U.si * U.si))))) - ((U.X * (U.s * U.s) * (U.p ystA 0 0 * (U.Xi * U.si * U.si))) * (dk hΩ 1 U.X)))) - ((-2) * (U.X * (U.X * (U.s * U.s) * (U.p ystA 0 0 * (U.Xi * U.si * U.si)))))) - (U.s * ((U.s * (((U.X * U.s * (U.p btA 0 0 * (U.Xi * U.si))) * (dk hΩ 1 (U.X * (U.p asA 0 0 * U.Xi)))) - ((U.X * (U.p asA 0 0 * U.Xi)) * (dk hΩ 1 (U.X * U.s * (U.p btA 0 0 * (U.Xi * U.si))))))) + ((-1) * ((U.X * U.s * (U.p btA 0 0 * (U.Xi * U.si))) * (U.X * (U.p asA 0 0 * U.Xi)))))))) - (((U.s * (((U.X * (U.p GtsA 0 0 * U.Xi)) * (dk hΩ 0 (U.gu * U.gv * U.X * (U.p NttA 0 0 * (U.gui * U.gvi * U.Xi))))) - ((U.X * (U.p asA 0 0 * U.Xi)) * (dk hΩ 0 (U.gu * U.gv * U.X * (U.p rtA 0 0 * (U.gui * U.gvi * U.Xi))))))) + ((U.s * U.s * U.X * (U.p GpsA 0 0 * (U.si * U.si * U.Xi))) * ((U.s * (dk hΩ 0 (U.gu * U.gv * U.X * (U.p NtpA 0 0 * (U.gui * U.gvi * U.Xi))))) - ((-2) * (U.gu * U.gv * U.X * (U.p NtpA 0 0 * (U.gui * U.gvi * U.Xi))))))) + ((U.s * U.s * U.X * (U.p GssA 0 0 * (U.si * U.si * U.Xi))) * ((U.s * (dk hΩ 0 (U.gu * U.gv * U.X * (U.p NtsA 0 0 * (U.gui * U.gvi * U.Xi))))) - ((-2) * (U.gu * U.gv * U.X * (U.p NtsA 0 0 * (U.gui * U.gvi * U.Xi)))))))) = 0 := by
  have h := z_ystv U.x
  rw [idn_ystv] at h
  simp only [E.ev, Int.cast_ofNat, Int.cast_neg, Int.cast_one, Int.cast_zero, U.pev, U.eX, U.es, U.es2, U.egu, U.egv, U.egu1, U.egv1, U.egu2, U.egv2] at h
  simp only [U.cX, U.cg, U.cs2, U.cs, U.cy]
  try simp only [← U.eX, U.pu0, U.pu1, U.pv0, U.pv1]
  try simp only [U.eX]
  linear_combination h
theorem f_yd2v : (((U.gv * (((U.s * ((U.X * (dk hΩ 1 (U.X * (U.s * U.s) * (U.p yd2A 0 0 * (U.Xi * U.si * U.si))))) - ((U.X * (U.s * U.s) * (U.p yd2A 0 0 * (U.Xi * U.si * U.si))) * (dk hΩ 1 U.X)))) - ((-2) * (U.X * (U.X * (U.s * U.s) * (U.p yd2A 0 0 * (U.Xi * U.si * U.si)))))) - (U.s * (((U.s * (((U.X * U.s * (U.p btA 0 0 * (U.Xi * U.si))) * (dk hΩ 1 (U.X * (U.p atA 0 0 * U.Xi)))) - ((U.X * (U.p atA 0 0 * U.Xi)) * (dk hΩ 1 (U.X * U.s * (U.p btA 0 0 * (U.Xi * U.si))))))) + ((-1) * ((U.X * U.s * (U.p btA 0 0 * (U.Xi * U.si))) * (U.X * (U.p atA 0 0 * U.Xi))))) - ((U.s ^ 2) * (((U.X * (U.p bpA 0 0 * U.Xi)) * (dk hΩ 1 (U.X * (U.p apA 0 0 * U.Xi)))) - ((U.X * (U.p apA 0 0 * U.Xi)) * (dk hΩ 1 (U.X * (U.p bpA 0 0 * U.Xi)))))))))) - (((U.s * (((U.X * (U.p GttA 0 0 * U.Xi)) * (dk hΩ 0 (U.gu * U.gv * U.X * (U.p NttA 0 0 * (U.gui * U.gvi * U.Xi))))) - ((U.X * (U.p atA 0 0 * U.Xi)) * (dk hΩ 0 (U.gu * U.gv * U.X * (U.p rtA 0 0 * (U.gui * U.gvi * U.Xi))))))) + ((U.s ^ 2) * (((U.X * (U.p GtpA 0 0 * U.Xi)) * ((U.s * (dk hΩ 0 (U.gu * U.gv * U.X * (U.p NtpA 0 0 * (U.gui * U.gvi * U.Xi))))) - ((-2) * (U.gu * U.gv * U.X * (U.p NtpA 0 0 * (U.gui * U.gvi * U.Xi)))))) + ((U.X * (U.p GtsA 0 0 * U.Xi)) * ((U.s * (dk hΩ 0 (U.gu * U.gv * U.X * (U.p NtsA 0 0 * (U.gui * U.gvi * U.Xi))))) - ((-2) * (U.gu * U.gv * U.X * (U.p NtsA 0 0 * (U.gui * U.gvi * U.Xi))))))))) - (U.s * ((((U.s ^ 2) * (((U.X * (U.p GtpA 0 0 * U.Xi)) * (dk hΩ 0 (U.gu * U.gv * U.X * (U.p NtpA 0 0 * (U.gui * U.gvi * U.Xi))))) - ((U.X * (U.p apA 0 0 * U.Xi)) * (dk hΩ 0 (U.gu * U.gv * U.X * (U.p rpA 0 0 * (U.gui * U.gvi * U.Xi))))))) + ((U.s * U.s * U.X * (U.p GppA 0 0 * (U.si * U.si * U.Xi))) * (dk hΩ 0 (U.gu * U.gv * U.X * (U.p NppA 0 0 * (U.gui * U.gvi * U.Xi)))))) + ((U.s * U.s * U.X * (U.p GpsA 0 0 * (U.si * U.si * U.Xi))) * (dk hΩ 0 (U.gu * U.gv * U.X * (U.p NpsA 0 0 * (U.gui * U.gvi * U.Xi))))))))) - ((-2) * ((U.gu * U.gv) * (U.X * U.X)))) = 0 := by
  have h := z_yd2v U.x
  rw [idn_yd2v] at h
  simp only [E.ev, Int.cast_ofNat, Int.cast_neg, Int.cast_one, Int.cast_zero, U.pev, U.eX, U.es, U.es2, U.egu, U.egv, U.egu1, U.egv1, U.egu2, U.egv2] at h
  simp only [U.cX, U.cg, U.cs2, U.cs, U.cy]
  try simp only [← U.eX, U.pu0, U.pu1, U.pv0, U.pv1]
  try simp only [U.eX]
  linear_combination h
theorem f_max1u : ((U.gu * ((((U.X * (dk hΩ 0 (U.X * (U.p bpA 0 0 * U.Xi)))) - ((U.X * (U.p bpA 0 0 * U.Xi)) * (dk hΩ 0 U.X))) - ((U.X * (U.p asA 0 0 * U.Xi)) * (dk hΩ 0 (U.X * (U.p atA 0 0 * U.Xi))))) + ((U.X * (U.p atA 0 0 * U.Xi)) * (dk hΩ 0 (U.X * (U.p asA 0 0 * U.Xi)))))) - (((((U.gu * U.gv * U.X * (U.p NtpA 0 0 * (U.gui * U.gvi * U.Xi))) * (dk hΩ 1 (U.X * (U.p atA 0 0 * U.Xi)))) + ((U.gu * U.gv * U.X * (U.p NppA 0 0 * (U.gui * U.gvi * U.Xi))) * (dk hΩ 1 (U.X * (U.p apA 0 0 * U.Xi))))) + ((U.gu * U.gv * U.X * (U.p NpsA 0 0 * (U.gui * U.gvi * U.Xi))) * (dk hΩ 1 (U.X * (U.p asA 0 0 * U.Xi))))) - ((U.gu * U.gv * U.X * (U.p rpA 0 0 * (U.gui * U.gvi * U.Xi))) * (dk hΩ 1 U.X)))) = 0 := by
  have h := z_max1u U.x
  rw [idn_max1u] at h
  simp only [E.ev, Int.cast_ofNat, Int.cast_neg, Int.cast_one, Int.cast_zero, U.pev, U.eX, U.es, U.es2, U.egu, U.egv, U.egu1, U.egv1, U.egu2, U.egv2] at h
  simp only [U.cX, U.cg, U.cs2, U.cs, U.cy]
  try simp only [← U.eX, U.pu0, U.pu1, U.pv0, U.pv1]
  try simp only [U.eX]
  linear_combination h
theorem f_max2u : ((U.gu * ((((U.X * (dk hΩ 0 (U.X * (U.p bsA 0 0 * U.Xi)))) - ((U.X * (U.p bsA 0 0 * U.Xi)) * (dk hΩ 0 U.X))) - ((U.X * (U.p atA 0 0 * U.Xi)) * (dk hΩ 0 (U.X * (U.p apA 0 0 * U.Xi))))) + ((U.X * (U.p apA 0 0 * U.Xi)) * (dk hΩ 0 (U.X * (U.p atA 0 0 * U.Xi)))))) - (((((U.gu * U.gv * U.X * (U.p NtsA 0 0 * (U.gui * U.gvi * U.Xi))) * (dk hΩ 1 (U.X * (U.p atA 0 0 * U.Xi)))) + ((U.gu * U.gv * U.X * (U.p NpsA 0 0 * (U.gui * U.gvi * U.Xi))) * (dk hΩ 1 (U.X * (U.p apA 0 0 * U.Xi))))) + ((U.gu * U.gv * U.X * (U.p NssA 0 0 * (U.gui * U.gvi * U.Xi))) * (dk hΩ 1 (U.X * (U.p asA 0 0 * U.Xi))))) - ((U.gu * U.gv * U.X * (U.p rsA 0 0 * (U.gui * U.gvi * U.Xi))) * (dk hΩ 1 U.X)))) = 0 := by
  have h := z_max2u U.x
  rw [idn_max2u] at h
  simp only [E.ev, Int.cast_ofNat, Int.cast_neg, Int.cast_one, Int.cast_zero, U.pev, U.eX, U.es, U.es2, U.egu, U.egv, U.egu1, U.egv1, U.egu2, U.egv2] at h
  simp only [U.cX, U.cg, U.cs2, U.cs, U.cy]
  try simp only [← U.eX, U.pu0, U.pu1, U.pv0, U.pv1]
  try simp only [U.eX]
  linear_combination h
theorem f_max0u : ((U.gu * (((U.s * ((U.X * (dk hΩ 0 (U.X * U.s * (U.p btA 0 0 * (U.Xi * U.si))))) - ((U.X * U.s * (U.p btA 0 0 * (U.Xi * U.si))) * (dk hΩ 0 U.X)))) - (U.X * (U.X * U.s * (U.p btA 0 0 * (U.Xi * U.si))))) - ((U.s ^ 2) * (((U.X * (U.p apA 0 0 * U.Xi)) * (dk hΩ 0 (U.X * (U.p asA 0 0 * U.Xi)))) - ((U.X * (U.p asA 0 0 * U.Xi)) * (dk hΩ 0 (U.X * (U.p apA 0 0 * U.Xi)))))))) - ((((U.gu * U.gv * U.X * (U.p NttA 0 0 * (U.gui * U.gvi * U.Xi))) * (dk hΩ 1 (U.X * (U.p atA 0 0 * U.Xi)))) + ((U.s ^ 2) * (((U.gu * U.gv * U.X * (U.p NtpA 0 0 * (U.gui * U.gvi * U.Xi))) * (dk hΩ 1 (U.X * (U.p apA 0 0 * U.Xi)))) + ((U.gu * U.gv * U.X * (U.p NtsA 0 0 * (U.gui * U.gvi * U.Xi))) * (dk hΩ 1 (U.X * (U.p asA 0 0 * U.Xi))))))) - ((U.gu * U.gv * U.X * (U.p rtA 0 0 * (U.gui * U.gvi * U.Xi))) * (dk hΩ 1 U.X)))) = 0 := by
  have h := z_max0u U.x
  rw [idn_max0u] at h
  simp only [E.ev, Int.cast_ofNat, Int.cast_neg, Int.cast_one, Int.cast_zero, U.pev, U.eX, U.es, U.es2, U.egu, U.egv, U.egu1, U.egv1, U.egu2, U.egv2] at h
  simp only [U.cX, U.cg, U.cs2, U.cs, U.cy]
  try simp only [← U.eX, U.pu0, U.pu1, U.pv0, U.pv1]
  try simp only [U.eX]
  linear_combination h
theorem f_ytpu : ((U.gu * (((U.X * (dk hΩ 0 (U.X * (U.p ytpA 0 0 * U.Xi)))) - ((U.X * (U.p ytpA 0 0 * U.Xi)) * (dk hΩ 0 U.X))) - (((U.X * (U.p bpA 0 0 * U.Xi)) * (dk hΩ 0 (U.X * (U.p atA 0 0 * U.Xi)))) - ((U.X * (U.p atA 0 0 * U.Xi)) * (dk hΩ 0 (U.X * (U.p bpA 0 0 * U.Xi))))))) - (((((U.X * (U.p GttA 0 0 * U.Xi)) * (dk hΩ 1 (U.gu * U.gv * U.X * (U.p NtpA 0 0 * (U.gui * U.gvi * U.Xi))))) + ((U.X * (U.p GtpA 0 0 * U.Xi)) * (dk hΩ 1 (U.gu * U.gv * U.X * (U.p NppA 0 0 * (U.gui * U.gvi * U.Xi)))))) + ((U.X * (U.p GtsA 0 0 * U.Xi)) * (dk hΩ 1 (U.gu * U.gv * U.X * (U.p NpsA 0 0 * (U.gui * U.gvi * U.Xi)))))) - ((U.X * (U.p atA 0 0 * U.Xi)) * (dk hΩ 1 (U.gu * U.gv * U.X * (U.p rpA 0 0 * (U.gui * U.gvi * U.Xi))))))) = 0 := by
  have h := z_ytpu U.x
  rw [idn_ytpu] at h
  simp only [E.ev, Int.cast_ofNat, Int.cast_neg, Int.cast_one, Int.cast_zero, U.pev, U.eX, U.es, U.es2, U.egu, U.egv, U.egu1, U.egv1, U.egu2, U.egv2] at h
  simp only [U.cX, U.cg, U.cs2, U.cs, U.cy]
  try simp only [← U.eX, U.pu0, U.pu1, U.pv0, U.pv1]
  try simp only [U.eX]
  linear_combination h
theorem f_ytsu : ((U.gu * (((U.X * (dk hΩ 0 (U.X * (U.p ytsA 0 0 * U.Xi)))) - ((U.X * (U.p ytsA 0 0 * U.Xi)) * (dk hΩ 0 U.X))) - (((U.X * (U.p bsA 0 0 * U.Xi)) * (dk hΩ 0 (U.X * (U.p atA 0 0 * U.Xi)))) - ((U.X * (U.p atA 0 0 * U.Xi)) * (dk hΩ 0 (U.X * (U.p bsA 0 0 * U.Xi))))))) - (((((U.X * (U.p GttA 0 0 * U.Xi)) * (dk hΩ 1 (U.gu * U.gv * U.X * (U.p NtsA 0 0 * (U.gui * U.gvi * U.Xi))))) + ((U.X * (U.p GtpA 0 0 * U.Xi)) * (dk hΩ 1 (U.gu * U.gv * U.X * (U.p NpsA 0 0 * (U.gui * U.gvi * U.Xi)))))) + ((U.X * (U.p GtsA 0 0 * U.Xi)) * (dk hΩ 1 (U.gu * U.gv * U.X * (U.p NssA 0 0 * (U.gui * U.gvi * U.Xi)))))) - ((U.X * (U.p atA 0 0 * U.Xi)) * (dk hΩ 1 (U.gu * U.gv * U.X * (U.p rsA 0 0 * (U.gui * U.gvi * U.Xi))))))) = 0 := by
  have h := z_ytsu U.x
  rw [idn_ytsu] at h
  simp only [E.ev, Int.cast_ofNat, Int.cast_neg, Int.cast_one, Int.cast_zero, U.pev, U.eX, U.es, U.es2, U.egu, U.egv, U.egu1, U.egv1, U.egu2, U.egv2] at h
  simp only [U.cX, U.cg, U.cs2, U.cs, U.cy]
  try simp only [← U.eX, U.pu0, U.pu1, U.pv0, U.pv1]
  try simp only [U.eX]
  linear_combination h
theorem f_ypsu : ((U.gu * (((U.s * ((U.X * (dk hΩ 0 (U.X * U.s * (U.p ypsA 0 0 * (U.Xi * U.si))))) - ((U.X * U.s * (U.p ypsA 0 0 * (U.Xi * U.si))) * (dk hΩ 0 U.X)))) - (U.X * (U.X * U.s * (U.p ypsA 0 0 * (U.Xi * U.si))))) - ((U.s ^ 2) * (((U.X * (U.p bsA 0 0 * U.Xi)) * (dk hΩ 0 (U.X * (U.p apA 0 0 * U.Xi)))) - ((U.X * (U.p apA 0 0 * U.Xi)) * (dk hΩ 0 (U.X * (U.p bsA 0 0 * U.Xi)))))))) - ((((U.s ^ 2) * (((U.X * (U.p GtpA 0 0 * U.Xi)) * (dk hΩ 1 (U.gu * U.gv * U.X * (U.p NtsA 0 0 * (U.gui * U.gvi * U.Xi))))) - ((U.X * (U.p apA 0 0 * U.Xi)) * (dk hΩ 1 (U.gu * U.gv * U.X * (U.p rsA 0 0 * (U.gui * U.gvi * U.Xi))))))) + ((U.s * U.s * U.X * (U.p GppA 0 0 * (U.si * U.si * U.Xi))) * (dk hΩ 1 (U.gu * U.gv * U.X * (U.p NpsA 0 0 * (U.gui * U.gvi * U.Xi)))))) + ((U.s * U.s * U.X * (U.p GpsA 0 0 * (U.si * U.si * U.Xi))) * (dk hΩ 1 (U.gu * U.gv * U.X * (U.p NssA 0 0 * (U.gui * U.gvi * U.Xi))))))) = 0 := by
  have h := z_ypsu U.x
  rw [idn_ypsu] at h
  simp only [E.ev, Int.cast_ofNat, Int.cast_neg, Int.cast_one, Int.cast_zero, U.pev, U.eX, U.es, U.es2, U.egu, U.egv, U.egu1, U.egv1, U.egu2, U.egv2] at h
  simp only [U.cX, U.cg, U.cs2, U.cs, U.cy]
  try simp only [← U.eX, U.pu0, U.pu1, U.pv0, U.pv1]
  try simp only [U.eX]
  linear_combination h
theorem f_yspu : ((U.gu * (((U.s * ((U.X * (dk hΩ 0 (U.X * U.s * (U.p yspA 0 0 * (U.Xi * U.si))))) - ((U.X * U.s * (U.p yspA 0 0 * (U.Xi * U.si))) * (dk hΩ 0 U.X)))) - (U.X * (U.X * U.s * (U.p yspA 0 0 * (U.Xi * U.si))))) - ((U.s ^ 2) * (((U.X * (U.p bpA 0 0 * U.Xi)) * (dk hΩ 0 (U.X * (U.p asA 0 0 * U.Xi)))) - ((U.X * (U.p asA 0 0 * U.Xi)) * (dk hΩ 0 (U.X * (U.p bpA 0 0 * U.Xi)))))))) - ((((U.s ^ 2) * (((U.X * (U.p GtsA 0 0 * U.Xi)) * (dk hΩ 1 (U.gu * U.gv * U.X * (U.p NtpA 0 0 * (U.gui * U.gvi * U.Xi))))) - ((U.X * (U.p asA 0 0 * U.Xi)) * (dk hΩ 1 (U.gu * U.gv * U.X * (U.p rpA 0 0 * (U.gui * U.gvi * U.Xi))))))) + ((U.s * U.s * U.X * (U.p GpsA 0 0 * (U.si * U.si * U.Xi))) * (dk hΩ 1 (U.gu * U.gv * U.X * (U.p NppA 0 0 * (U.gui * U.gvi * U.Xi)))))) + ((U.s * U.s * U.X * (U.p GssA 0 0 * (U.si * U.si * U.Xi))) * (dk hΩ 1 (U.gu * U.gv * U.X * (U.p NpsA 0 0 * (U.gui * U.gvi * U.Xi))))))) = 0 := by
  have h := z_yspu U.x
  rw [idn_yspu] at h
  simp only [E.ev, Int.cast_ofNat, Int.cast_neg, Int.cast_one, Int.cast_zero, U.pev, U.eX, U.es, U.es2, U.egu, U.egv, U.egu1, U.egv1, U.egu2, U.egv2] at h
  simp only [U.cX, U.cg, U.cs2, U.cs, U.cy]
  try simp only [← U.eX, U.pu0, U.pu1, U.pv0, U.pv1]
  try simp only [U.eX]
  linear_combination h
theorem f_yd1u : ((U.gu * (((U.s * ((U.X * (dk hΩ 0 (U.X * U.s * (U.p yd1A 0 0 * (U.Xi * U.si))))) - ((U.X * U.s * (U.p yd1A 0 0 * (U.Xi * U.si))) * (dk hΩ 0 U.X)))) - (U.X * (U.X * U.s * (U.p yd1A 0 0 * (U.Xi * U.si))))) - ((U.s ^ 2) * ((((U.X * (U.p bpA 0 0 * U.Xi)) * (dk hΩ 0 (U.X * (U.p apA 0 0 * U.Xi)))) - ((U.X * (U.p apA 0 0 * U.Xi)) * (dk hΩ 0 (U.X * (U.p bpA 0 0 * U.Xi))))) - (((U.X * (U.p bsA 0 0 * U.Xi)) * (dk hΩ 0 (U.X * (U.p asA 0 0 * U.Xi)))) - ((U.X * (U.p asA 0 0 * U.Xi)) * (dk hΩ 0 (U.X * (U.p bsA 0 0 * U.Xi))))))))) - ((((U.s ^ 2) * (((((U.X * (U.p GtpA 0 0 * U.Xi)) * (dk hΩ 1 (U.gu * U.gv * U.X * (U.p NtpA 0 0 * (U.gui * U.gvi * U.Xi))))) - ((U.X * (U.p apA 0 0 * U.Xi)) * (dk hΩ 1 (U.gu * U.gv * U.X * (U.p rpA 0 0 * (U.gui * U.gvi * U.Xi)))))) - ((U.X * (U.p GtsA 0 0 * U.Xi)) * (dk hΩ 1 (U.gu * U.gv * U.X * (U.p NtsA 0 0 * (U.gui * U.gvi * U.Xi)))))) + ((U.X * (U.p asA 0 0 * U.Xi)) * (dk hΩ 1 (U.gu * U.gv * U.X * (U.p rsA 0 0 * (U.gui * U.gvi * U.Xi))))))) + ((U.s * U.s * U.X * (U.p GppA 0 0 * (U.si * U.si * U.Xi))) * (dk hΩ 1 (U.gu * U.gv * U.X * (U.p NppA 0 0 * (U.gui * U.gvi * U.Xi)))))) - ((U.s * U.s * U.X * (U.p GssA 0 0 * (U.si * U.si * U.Xi))) * (dk hΩ 1 (U.gu * U.gv * U.X * (U.p NssA 0 0 * (U.gui * U.gvi * U.Xi))))))) = 0 := by
  have h := z_yd1u U.x
  rw [idn_yd1u] at h
  simp only [E.ev, Int.cast_ofNat, Int.cast_neg, Int.cast_one, Int.cast_zero, U.pev, U.eX, U.es, U.es2, U.egu, U.egv, U.egu1, U.egv1, U.egu2, U.egv2] at h
  simp only [U.cX, U.cg, U.cs2, U.cs, U.cy]
  try simp only [← U.eX, U.pu0, U.pu1, U.pv0, U.pv1]
  try simp only [U.eX]
  linear_combination h
theorem f_yptu : ((U.gu * (((U.s * ((U.X * (dk hΩ 0 (U.X * (U.s * U.s) * (U.p yptA 0 0 * (U.Xi * U.si * U.si))))) - ((U.X * (U.s * U.s) * (U.p yptA 0 0 * (U.Xi * U.si * U.si))) * (dk hΩ 0 U.X)))) - (2 * (U.X * (U.X * (U.s * U.s) * (U.p yptA 0 0 * (U.Xi * U.si * U.si)))))) - (U.s * ((U.s * (((U.X * U.s * (U.p btA 0 0 * (U.Xi * U.si))) * (dk hΩ 0 (U.X * (U.p apA 0 0 * U.Xi)))) - ((U.X * (U.p apA 0 0 * U.Xi)) * (dk hΩ 0 (U.X * U.s * (U.p btA 0 0 * (U.Xi * U.si))))))) + ((U.X * U.s * (U.p btA 0 0 * (U.Xi * U.si))) * (U.X * (U.p apA 0 0 * U.Xi))))))) - (((U.s * (((U.X * (U.p GtpA 0 0 * U.Xi)) * (dk hΩ 1 (U.gu * U.gv * U.X * (U.p NttA 0 0 * (U.gui * U.gvi * U.Xi))))) - ((U.X * (U.p apA 0 0 * U.Xi)) * (dk hΩ 1 (U.gu * U.gv * U.X * (U.p rtA 0 0 * (U.gui * U.gvi * U.Xi))))))) + ((U.s * U.s * U.X * (U.p GppA 0 0 * (U.si * U.si * U.Xi))) * ((U.s * (dk hΩ 1 (U.gu * U.gv * U.X * (U.p NtpA 0 0 * (U.gui * U.gvi * U.Xi))))) - (2 * (U.gu * U.gv * U.X * (U.p NtpA 0 0 * (U.gui * U.gvi * U.Xi))))))) + ((U.s * U.s * U.X * (U.p GpsA 0 0 * (U.si * U.si * U.Xi))) * ((U.s * (dk hΩ 1 (U.gu * U.gv * U.X * (U.p NtsA 0 0 * (U.gui * U.gvi * U.Xi))))) - (2 * (U.gu * U.gv * U.X * (U.p NtsA 0 0 * (U.gui * U.gvi * U.Xi)))))))) = 0 := by
  have h := z_yptu U.x
  rw [idn_yptu] at h
  simp only [E.ev, Int.cast_ofNat, Int.cast_neg, Int.cast_one, Int.cast_zero, U.pev, U.eX, U.es, U.es2, U.egu, U.egv, U.egu1, U.egv1, U.egu2, U.egv2] at h
  simp only [U.cX, U.cg, U.cs2, U.cs, U.cy]
  try simp only [← U.eX, U.pu0, U.pu1, U.pv0, U.pv1]
  try simp only [U.eX]
  linear_combination h
theorem f_ystu : ((U.gu * (((U.s * ((U.X * (dk hΩ 0 (U.X * (U.s * U.s) * (U.p ystA 0 0 * (U.Xi * U.si * U.si))))) - ((U.X * (U.s * U.s) * (U.p ystA 0 0 * (U.Xi * U.si * U.si))) * (dk hΩ 0 U.X)))) - (2 * (U.X * (U.X * (U.s * U.s) * (U.p ystA 0 0 * (U.Xi * U.si * U.si)))))) - (U.s * ((U.s * (((U.X * U.s * (U.p btA 0 0 * (U.Xi * U.si))) * (dk hΩ 0 (U.X * (U.p asA 0 0 * U.Xi)))) - ((U.X * (U.p asA 0 0 * U.Xi)) * (dk hΩ 0 (U.X * U.s * (U.p btA 0 0 * (U.Xi * U.si))))))) + ((U.X * U.s * (U.p btA 0 0 * (U.Xi * U.si))) * (U.X * (U.p asA 0 0 * U.Xi))))))) - (((U.s * (((U.X * (U.p GtsA 0 0 * U.Xi)) * (dk hΩ 1 (U.gu * U.gv * U.X * (U.p NttA 0 0 * (U.gui * U.gvi * U.Xi))))) - ((U.X * (U.p asA 0 0 * U.Xi)) * (dk hΩ 1 (U.gu * U.gv * U.X * (U.p rtA 0 0 * (U.gui * U.gvi * U.Xi))))))) + ((U.s * U.s * U.X * (U.p GpsA 0 0 * (U.si * U.si * U.Xi))) * ((U.s * (dk hΩ 1 (U.gu * U.gv * U.X * (U.p NtpA 0 0 * (U.gui * U.gvi * U.Xi))))) - (2 * (U.gu * U.gv * U.X * (U.p NtpA 0 0 * (U.gui * U.gvi * U.Xi))))))) + ((U.s * U.s * U.X * (U.p GssA 0 0 * (U.si * U.si * U.Xi))) * ((U.s * (dk hΩ 1 (U.gu * U.gv * U.X * (U.p NtsA 0 0 * (U.gui * U.gvi * U.Xi))))) - (2 * (U.gu * U.gv * U.X * (U.p NtsA 0 0 * (U.gui * U.gvi * U.Xi)))))))) = 0 := by
  have h := z_ystu U.x
  rw [idn_ystu] at h
  simp only [E.ev, Int.cast_ofNat, Int.cast_neg, Int.cast_one, Int.cast_zero, U.pev, U.eX, U.es, U.es2, U.egu, U.egv, U.egu1, U.egv1, U.egu2, U.egv2] at h
  simp only [U.cX, U.cg, U.cs2, U.cs, U.cy]
  try simp only [← U.eX, U.pu0, U.pu1, U.pv0, U.pv1]
  try simp only [U.eX]
  linear_combination h
theorem f_yd2u : (((U.gu * (((U.s * ((U.X * (dk hΩ 0 (U.X * (U.s * U.s) * (U.p yd2A 0 0 * (U.Xi * U.si * U.si))))) - ((U.X * (U.s * U.s) * (U.p yd2A 0 0 * (U.Xi * U.si * U.si))) * (dk hΩ 0 U.X)))) - (2 * (U.X * (U.X * (U.s * U.s) * (U.p yd2A 0 0 * (U.Xi * U.si * U.si)))))) - (U.s * (((U.s * (((U.X * U.s * (U.p btA 0 0 * (U.Xi * U.si))) * (dk hΩ 0 (U.X * (U.p atA 0 0 * U.Xi)))) - ((U.X * (U.p atA 0 0 * U.Xi)) * (dk hΩ 0 (U.X * U.s * (U.p btA 0 0 * (U.Xi * U.si))))))) + ((U.X * U.s * (U.p btA 0 0 * (U.Xi * U.si))) * (U.X * (U.p atA 0 0 * U.Xi)))) - ((U.s ^ 2) * (((U.X * (U.p bpA 0 0 * U.Xi)) * (dk hΩ 0 (U.X * (U.p apA 0 0 * U.Xi)))) - ((U.X * (U.p apA 0 0 * U.Xi)) * (dk hΩ 0 (U.X * (U.p bpA 0 0 * U.Xi)))))))))) - (((U.s * (((U.X * (U.p GttA 0 0 * U.Xi)) * (dk hΩ 1 (U.gu * U.gv * U.X * (U.p NttA 0 0 * (U.gui * U.gvi * U.Xi))))) - ((U.X * (U.p atA 0 0 * U.Xi)) * (dk hΩ 1 (U.gu * U.gv * U.X * (U.p rtA 0 0 * (U.gui * U.gvi * U.Xi))))))) + ((U.s ^ 2) * (((U.X * (U.p GtpA 0 0 * U.Xi)) * ((U.s * (dk hΩ 1 (U.gu * U.gv * U.X * (U.p NtpA 0 0 * (U.gui * U.gvi * U.Xi))))) - (2 * (U.gu * U.gv * U.X * (U.p NtpA 0 0 * (U.gui * U.gvi * U.Xi)))))) + ((U.X * (U.p GtsA 0 0 * U.Xi)) * ((U.s * (dk hΩ 1 (U.gu * U.gv * U.X * (U.p NtsA 0 0 * (U.gui * U.gvi * U.Xi))))) - (2 * (U.gu * U.gv * U.X * (U.p NtsA 0 0 * (U.gui * U.gvi * U.Xi))))))))) - (U.s * ((((U.s ^ 2) * (((U.X * (U.p GtpA 0 0 * U.Xi)) * (dk hΩ 1 (U.gu * U.gv * U.X * (U.p NtpA 0 0 * (U.gui * U.gvi * U.Xi))))) - ((U.X * (U.p apA 0 0 * U.Xi)) * (dk hΩ 1 (U.gu * U.gv * U.X * (U.p rpA 0 0 * (U.gui * U.gvi * U.Xi))))))) + ((U.s * U.s * U.X * (U.p GppA 0 0 * (U.si * U.si * U.Xi))) * (dk hΩ 1 (U.gu * U.gv * U.X * (U.p NppA 0 0 * (U.gui * U.gvi * U.Xi)))))) + ((U.s * U.s * U.X * (U.p GpsA 0 0 * (U.si * U.si * U.Xi))) * (dk hΩ 1 (U.gu * U.gv * U.X * (U.p NpsA 0 0 * (U.gui * U.gvi * U.Xi))))))))) - (2 * ((U.gu * U.gv) * (U.X * U.X)))) = 0 := by
  have h := z_yd2u U.x
  rw [idn_yd2u] at h
  simp only [E.ev, Int.cast_ofNat, Int.cast_neg, Int.cast_one, Int.cast_zero, U.pev, U.eX, U.es, U.es2, U.egu, U.egv, U.egu1, U.egv1, U.egu2, U.egv2] at h
  simp only [U.cX, U.cg, U.cs2, U.cs, U.cy]
  try simp only [← U.eX, U.pu0, U.pu1, U.pv0, U.pv1]
  try simp only [U.eX]
  linear_combination h
theorem f_pt : ((((U.X * (U.p atA 0 0 * U.Xi)) * (U.gu * U.gv * U.X * (U.p rtA 0 0 * (U.gui * U.gvi * U.Xi)))) + ((U.s ^ 2) * (((U.X * (U.p apA 0 0 * U.Xi)) * (U.gu * U.gv * U.X * (U.p rpA 0 0 * (U.gui * U.gvi * U.Xi)))) + ((U.X * (U.p asA 0 0 * U.Xi)) * (U.gu * U.gv * U.X * (U.p rsA 0 0 * (U.gui * U.gvi * U.Xi))))))) - (U.X * (U.gu * U.gv * U.X * (U.p ptA 0 0 * (U.gui * U.gvi * U.Xi))))) = 0 := by
  have h := z_pt U.x
  rw [idn_pt] at h
  simp only [E.ev, Int.cast_ofNat, Int.cast_neg, Int.cast_one, Int.cast_zero, U.pev, U.eX, U.es, U.es2, U.egu, U.egv, U.egu1, U.egv1, U.egu2, U.egv2] at h
  simp only [U.cX, U.cg, U.cs2, U.cs, U.cy]
  try simp only [← U.eX, U.pu0, U.pu1, U.pv0, U.pv1]
  try simp only [U.eX]
  linear_combination h
theorem f_be : ((((U.X * (U.p atA 0 0 * U.Xi)) * (U.X * U.s * (U.p btA 0 0 * (U.Xi * U.si)))) + (U.s * (((U.X * (U.p apA 0 0 * U.Xi)) * (U.X * (U.p bpA 0 0 * U.Xi))) + ((U.X * (U.p asA 0 0 * U.Xi)) * (U.X * (U.p bsA 0 0 * U.Xi)))))) - (U.X * (U.X * U.s * (U.p beA 0 0 * (U.Xi * U.si))))) = 0 := by
  have h := z_be U.x
  rw [idn_be] at h
  simp only [E.ev, Int.cast_ofNat, Int.cast_neg, Int.cast_one, Int.cast_zero, U.pev, U.eX, U.es, U.es2, U.egu, U.egv, U.egu1, U.egv1, U.egu2, U.egv2] at h
  simp only [U.cX, U.cg, U.cs2, U.cs, U.cy]
  try simp only [← U.eX, U.pu0, U.pu1, U.pv0, U.pv1]
  try simp only [U.eX]
  linear_combination h
theorem f_Cuv : (((((((((4 * (U.s ^ 2)) * (U.gv * (((((U.s * (dk hΩ 1 (U.X * U.s * (U.p btA 0 0 * (U.Xi * U.si))))) - ((-1) * (U.X * U.s * (U.p btA 0 0 * (U.Xi * U.si))))) * (dk hΩ 1 (U.X * (U.p atA 0 0 * U.Xi)))) + ((U.s ^ 2) * (((dk hΩ 1 (U.X * (U.p bpA 0 0 * U.Xi))) * (dk hΩ 1 (U.X * (U.p apA 0 0 * U.Xi)))) + ((dk hΩ 1 (U.X * (U.p bsA 0 0 * U.Xi))) * (dk hΩ 1 (U.X * (U.p asA 0 0 * U.Xi))))))) - ((dk hΩ 1 U.X) * ((U.s * (dk hΩ 1 (U.X * U.s * (U.p beA 0 0 * (U.Xi * U.si))))) - ((-1) * (U.X * U.s * (U.p beA 0 0 * (U.Xi * U.si))))))))) - ((U.s ^ 2) * ((dk hΩ 1 U.X) * (dk hΩ 0 (U.gu * U.gv * U.X * (U.p ptA 0 0 * (U.gui * U.gvi * U.Xi))))))) - ((((((U.s ^ 2) * ((dk hΩ 1 (U.X * (U.p GttA 0 0 * U.Xi))) * (dk hΩ 0 (U.gu * U.gv * U.X * (U.p NttA 0 0 * (U.gui * U.gvi * U.Xi)))))) + ((2 * ((U.s ^ 2) * U.s)) * (((dk hΩ 1 (U.X * (U.p GtpA 0 0 * U.Xi))) * ((U.s * (dk hΩ 0 (U.gu * U.gv * U.X * (U.p NtpA 0 0 * (U.gui * U.gvi * U.Xi))))) + (2 * (U.gu * U.gv * U.X * (U.p NtpA 0 0 * (U.gui * U.gvi * U.Xi)))))) + ((dk hΩ 1 (U.X * (U.p GtsA 0 0 * U.Xi))) * ((U.s * (dk hΩ 0 (U.gu * U.gv * U.X * (U.p NtsA 0 0 * (U.gui * U.gvi * U.Xi))))) + (2 * (U.gu * U.gv * U.X * (U.p NtsA 0 0 * (U.gui * U.gvi * U.Xi))))))))) + (((U.s * (dk hΩ 1 (U.s * U.s * U.X * (U.p GppA 0 0 * (U.si * U.si * U.Xi))))) - ((-2) * (U.s * U.s * U.X * (U.p GppA 0 0 * (U.si * U.si * U.Xi))))) * ((U.s * (dk hΩ 0 (U.gu * U.gv * U.X * (U.p NppA 0 0 * (U.gui * U.gvi * U.Xi))))) + (2 * (U.gu * U.gv * U.X * (U.p NppA 0 0 * (U.gui * U.gvi * U.Xi))))))) + (((U.s * (dk hΩ 1 (U.s * U.s * U.X * (U.p GssA 0 0 * (U.si * U.si * U.Xi))))) - ((-2) * (U.s * U.s * U.X * (U.p GssA 0 0 * (U.si * U.si * U.Xi))))) * ((U.s * (dk hΩ 0 (U.gu * U.gv * U.X * (U.p NssA 0 0 * (U.gui * U.gvi * U.Xi))))) + (2 * (U.gu * U.gv * U.X * (U.p NssA 0 0 * (U.gui * U.gvi * U.Xi))))))) + (2 * (((U.s * (dk hΩ 1 (U.s * U.s * U.X * (U.p GpsA 0 0 * (U.si * U.si * U.Xi))))) - ((-2) * (U.s * U.s * U.X * (U.p GpsA 0 0 * (U.si * U.si * U.Xi))))) * ((U.s * (dk hΩ 0 (U.gu * U.gv * U.X * (U.p NpsA 0 0 * (U.gui * U.gvi * U.Xi))))) + (2 * (U.gu * U.gv * U.X * (U.p NpsA 0 0 * (U.gui * U.gvi * U.Xi))))))))) + ((2 * U.s) * ((U.s * ((dk hΩ 0 (U.gu * U.gv * U.X * (U.p rtA 0 0 * (U.gui * U.gvi * U.Xi)))) * (dk hΩ 1 (U.X * (U.p atA 0 0 * U.Xi))))) + ((U.s ^ 2) * ((((U.s * (dk hΩ 0 (U.gu * U.gv * U.X * (U.p rpA 0 0 * (U.gui * U.gvi * U.Xi))))) + (2 * (U.gu * U.gv * U.X * (U.p rpA 0 0 * (U.gui * U.gvi * U.Xi))))) * (dk hΩ 1 (U.X * (U.p apA 0 0 * U.Xi)))) + (((U.s * (dk hΩ 0 (U.gu * U.gv * U.X * (U.p rsA 0 0 * (U.gui * U.gvi * U.Xi))))) + (2 * (U.gu * U.gv * U.X * (U.p rsA 0 0 * (U.gui * U.gvi * U.Xi))))) * (dk hΩ 1 (U.X * (U.p asA 0 0 * U.Xi))))))))) + (((U.s ^ 2) * (U.gu1 * U.gv)) * (U.X * (dk hΩ 1 U.X)))) + (3 * (((U.s ^ 2) * (U.gu * U.gv)) * ((dk hΩ 0 U.X) * (dk hΩ 1 U.X))))) + (8 * ((U.s * (U.gu * U.gv)) * (U.X * (dk hΩ 1 U.X))))) + (((((U.s ^ 2) * (U.gu1 * U.gv1)) + (2 * (U.s * ((U.gu1 * U.gv) + (U.gu * U.gv1))))) + (8 * (U.gu * U.gv))) * (U.X * U.X))) = 0 := by
  have h := z_Cuv U.x
  rw [idn_Cuv] at h
  simp only [E.ev, Int.cast_ofNat, Int.cast_neg, Int.cast_one, Int.cast_zero, U.pev, U.eX, U.es, U.es2, U.egu, U.egv, U.egu1, U.egv1, U.egu2, U.egv2] at h
  simp only [U.cX, U.cg, U.cs2, U.cs, U.cy]
  try simp only [← U.eX, U.pu0, U.pu1, U.pv0, U.pv1]
  try simp only [U.eX]
  linear_combination h
theorem f_Ctl : (((4 * (((U.s ^ 2) * (U.gu * U.gv)) * ((((((U.s * (dk hΩ 1 (U.X * U.s * (U.p btA 0 0 * (U.Xi * U.si))))) - ((-1) * (U.X * U.s * (U.p btA 0 0 * (U.Xi * U.si))))) * (dk hΩ 0 (U.X * (U.p atA 0 0 * U.Xi)))) + ((U.s ^ 2) * (((dk hΩ 1 (U.X * (U.p bpA 0 0 * U.Xi))) * (dk hΩ 0 (U.X * (U.p apA 0 0 * U.Xi)))) + ((dk hΩ 1 (U.X * (U.p bsA 0 0 * U.Xi))) * (dk hΩ 0 (U.X * (U.p asA 0 0 * U.Xi))))))) - ((dk hΩ 0 U.X) * ((U.s * (dk hΩ 1 (U.X * U.s * (U.p beA 0 0 * (U.Xi * U.si))))) - ((-1) * (U.X * U.s * (U.p beA 0 0 * (U.Xi * U.si))))))) + (((((U.s * (dk hΩ 0 (U.X * U.s * (U.p btA 0 0 * (U.Xi * U.si))))) - (U.X * U.s * (U.p btA 0 0 * (U.Xi * U.si)))) * (dk hΩ 1 (U.X * (U.p atA 0 0 * U.Xi)))) + ((U.s ^ 2) * (((dk hΩ 0 (U.X * (U.p bpA 0 0 * U.Xi))) * (dk hΩ 1 (U.X * (U.p apA 0 0 * U.Xi)))) + ((dk hΩ 0 (U.X * (U.p bsA 0 0 * U.Xi))) * (dk hΩ 1 (U.X * (U.p asA 0 0 * U.Xi))))))) - ((dk hΩ 1 U.X) * ((U.s * (dk hΩ 0 (U.X * U.s * (U.p beA 0 0 * (U.Xi * U.si))))) - (U.X * U.s * (U.p beA 0 0 * (U.Xi * U.si))))))))) + ((U.gu * (((2 * (U.s * ((U.s * ((dk hΩ 0 (U.gu * U.gv * U.X * (U.p rtA 0 0 * (U.gui * U.gvi * U.Xi)))) * (dk hΩ 0 (U.X * (U.p atA 0 0 * U.Xi))))) + ((U.s ^ 2) * ((((U.s * (dk hΩ 0 (U.gu * U.gv * U.X * (U.p rpA 0 0 * (U.gui * U.gvi * U.Xi))))) + (2 * (U.gu * U.gv * U.X * (U.p rpA 0 0 * (U.gui * U.gvi * U.Xi))))) * (dk hΩ 0 (U.X * (U.p apA 0 0 * U.Xi)))) + (((U.s * (dk hΩ 0 (U.gu * U.gv * U.X * (U.p rsA 0 0 * (U.gui * U.gvi * U.Xi))))) + (2 * (U.gu * U.gv * U.X * (U.p rsA 0 0 * (U.gui * U.gvi * U.Xi))))) * (dk hΩ 0 (U.X * (U.p asA 0 0 * U.Xi))))))))) - ((U.s ^ 2) * ((dk hΩ 0 U.X) * (dk hΩ 0 (U.gu * U.gv * U.X * (U.p ptA 0 0 * (U.gui * U.gvi * U.Xi))))))) - ((((((U.s ^ 2) * ((dk hΩ 0 (U.X * (U.p GttA 0 0 * U.Xi))) * (dk hΩ 0 (U.gu * U.gv * U.X * (U.p NttA 0 0 * (U.gui * U.gvi * U.Xi)))))) + ((2 * ((U.s ^ 2) * U.s)) * (((dk hΩ 0 (U.X * (U.p GtpA 0 0 * U.Xi))) * ((U.s * (dk hΩ 0 (U.gu * U.gv * U.X * (U.p NtpA 0 0 * (U.gui * U.gvi * U.Xi))))) + (2 * (U.gu * U.gv * U.X * (U.p NtpA 0 0 * (U.gui * U.gvi * U.Xi)))))) + ((dk hΩ 0 (U.X * (U.p GtsA 0 0 * U.Xi))) * ((U.s * (dk hΩ 0 (U.gu * U.gv * U.X * (U.p NtsA 0 0 * (U.gui * U.gvi * U.Xi))))) + (2 * (U.gu * U.gv * U.X * (U.p NtsA 0 0 * (U.gui * U.gvi * U.Xi))))))))) + (((U.s * (dk hΩ 0 (U.s * U.s * U.X * (U.p GppA 0 0 * (U.si * U.si * U.Xi))))) - (2 * (U.s * U.s * U.X * (U.p GppA 0 0 * (U.si * U.si * U.Xi))))) * ((U.s * (dk hΩ 0 (U.gu * U.gv * U.X * (U.p NppA 0 0 * (U.gui * U.gvi * U.Xi))))) + (2 * (U.gu * U.gv * U.X * (U.p NppA 0 0 * (U.gui * U.gvi * U.Xi))))))) + (((U.s * (dk hΩ 0 (U.s * U.s * U.X * (U.p GssA 0 0 * (U.si * U.si * U.Xi))))) - (2 * (U.s * U.s * U.X * (U.p GssA 0 0 * (U.si * U.si * U.Xi))))) * ((U.s * (dk hΩ 0 (U.gu * U.gv * U.X * (U.p NssA 0 0 * (U.gui * U.gvi * U.Xi))))) + (2 * (U.gu * U.gv * U.X * (U.p NssA 0 0 * (U.gui * U.gvi * U.Xi))))))) + (2 * (((U.s * (dk hΩ 0 (U.s * U.s * U.X * (U.p GpsA 0 0 * (U.si * U.si * U.Xi))))) - (2 * (U.s * U.s * U.X * (U.p GpsA 0 0 * (U.si * U.si * U.Xi))))) * ((U.s * (dk hΩ 0 (U.gu * U.gv * U.X * (U.p NpsA 0 0 * (U.gui * U.gvi * U.Xi))))) + (2 * (U.gu * U.gv * U.X * (U.p NpsA 0 0 * (U.gui * U.gvi * U.Xi)))))))))) + ((U.gu * U.gv) * ((((((2 * ((U.s ^ 2) * U.gu2)) - (8 * U.gu)) - (4 * (U.s * U.gu1))) * (U.X * U.X)) + ((((U.s ^ 2) * U.gu1) + (8 * (U.s * U.gu))) * (U.X * (dk hΩ 0 U.X)))) + ((3 * ((U.s ^ 2) * U.gu)) * ((dk hΩ 0 U.X) * (dk hΩ 0 U.X))))))) + ((U.gv * (((2 * (U.s * ((U.s * ((dk hΩ 1 (U.gu * U.gv * U.X * (U.p rtA 0 0 * (U.gui * U.gvi * U.Xi)))) * (dk hΩ 1 (U.X * (U.p atA 0 0 * U.Xi))))) + ((U.s ^ 2) * ((((U.s * (dk hΩ 1 (U.gu * U.gv * U.X * (U.p rpA 0 0 * (U.gui * U.gvi * U.Xi))))) + ((-2) * (U.gu * U.gv * U.X * (U.p rpA 0 0 * (U.gui * U.gvi * U.Xi))))) * (dk hΩ 1 (U.X * (U.p apA 0 0 * U.Xi)))) + (((U.s * (dk hΩ 1 (U.gu * U.gv * U.X * (U.p rsA 0 0 * (U.gui * U.gvi * U.Xi))))) + ((-2) * (U.gu * U.gv * U.X * (U.p rsA 0 0 * (U.gui * U.gvi * U.Xi))))) * (dk hΩ 1 (U.X * (U.p asA 0 0 * U.Xi))))))))) - ((U.s ^ 2) * ((dk hΩ 1 U.X) * (dk hΩ 1 (U.gu * U.gv * U.X * (U.p ptA 0 0 * (U.gui * U.gvi * U.Xi))))))) - ((((((U.s ^ 2) * ((dk hΩ 1 (U.X * (U.p GttA 0 0 * U.Xi))) * (dk hΩ 1 (U.gu * U.gv * U.X * (U.p NttA 0 0 * (U.gui * U.gvi * U.Xi)))))) + ((2 * ((U.s ^ 2) * U.s)) * (((dk hΩ 1 (U.X * (U.p GtpA 0 0 * U.Xi))) * ((U.s * (dk hΩ 1 (U.gu * U.gv * U.X * (U.p NtpA 0 0 * (U.gui * U.gvi * U.Xi))))) + ((-2) * (U.gu * U.gv * U.X * (U.p NtpA 0 0 * (U.gui * U.gvi * U.Xi)))))) + ((dk hΩ 1 (U.X * (U.p GtsA 0 0 * U.Xi))) * ((U.s * (dk hΩ 1 (U.gu * U.gv * U.X * (U.p NtsA 0 0 * (U.gui * U.gvi * U.Xi))))) + ((-2) * (U.gu * U.gv * U.X * (U.p NtsA 0 0 * (U.gui * U.gvi * U.Xi))))))))) + (((U.s * (dk hΩ 1 (U.s * U.s * U.X * (U.p GppA 0 0 * (U.si * U.si * U.Xi))))) - ((-2) * (U.s * U.s * U.X * (U.p GppA 0 0 * (U.si * U.si * U.Xi))))) * ((U.s * (dk hΩ 1 (U.gu * U.gv * U.X * (U.p NppA 0 0 * (U.gui * U.gvi * U.Xi))))) + ((-2) * (U.gu * U.gv * U.X * (U.p NppA 0 0 * (U.gui * U.gvi * U.Xi))))))) + (((U.s * (dk hΩ 1 (U.s * U.s * U.X * (U.p GssA 0 0 * (U.si * U.si * U.Xi))))) - ((-2) * (U.s * U.s * U.X * (U.p GssA 0 0 * (U.si * U.si * U.Xi))))) * ((U.s * (dk hΩ 1 (U.gu * U.gv * U.X * (U.p NssA 0 0 * (U.gui * U.gvi * U.Xi))))) + ((-2) * (U.gu * U.gv * U.X * (U.p NssA 0 0 * (U.gui * U.gvi * U.Xi))))))) + (2 * (((U.s * (dk hΩ 1 (U.s * U.s * U.X * (U.p GpsA 0 0 * (U.si * U.si * U.Xi))))) - ((-2) * (U.s * U.s * U.X * (U.p GpsA 0 0 * (U.si * U.si * U.Xi))))) * ((U.s * (dk hΩ 1 (U.gu * U.gv * U.X * (U.p NpsA 0 0 * (U.gui * U.gvi * U.Xi))))) + ((-2) * (U.gu * U.gv * U.X * (U.p NpsA 0 0 * (U.gui * U.gvi * U.Xi)))))))))) + ((U.gu * U.gv) * ((((((2 * ((U.s ^ 2) * U.gv2)) - (8 * U.gv)) - ((-4) * (U.s * U.gv1))) * (U.X * U.X)) + ((((U.s ^ 2) * U.gv1) + ((-8) * (U.s * U.gv))) * (U.X * (dk hΩ 1 U.X)))) + ((3 * ((U.s ^ 2) * U.gv)) * ((dk hΩ 1 U.X) * (dk hΩ 1 U.X))))))) = 0 := by
  have h := z_Ctl U.x
  rw [idn_Ctl] at h
  simp only [E.ev, Int.cast_ofNat, Int.cast_neg, Int.cast_one, Int.cast_zero, U.pev, U.eX, U.es, U.es2, U.egu, U.egv, U.egu1, U.egv1, U.egu2, U.egv2] at h
  simp only [U.cX, U.cg, U.cs2, U.cs, U.cy]
  try simp only [← U.eX, U.pu0, U.pu1, U.pv0, U.pv1]
  try simp only [U.eX]
  linear_combination h
theorem f_Ctr : (((U.gu * (((2 * (U.s * ((U.s * ((dk hΩ 0 (U.gu * U.gv * U.X * (U.p rtA 0 0 * (U.gui * U.gvi * U.Xi)))) * (dk hΩ 0 (U.X * (U.p atA 0 0 * U.Xi))))) + ((U.s ^ 2) * ((((U.s * (dk hΩ 0 (U.gu * U.gv * U.X * (U.p rpA 0 0 * (U.gui * U.gvi * U.Xi))))) + (2 * (U.gu * U.gv * U.X * (U.p rpA 0 0 * (U.gui * U.gvi * U.Xi))))) * (dk hΩ 0 (U.X * (U.p apA 0 0 * U.Xi)))) + (((U.s * (dk hΩ 0 (U.gu * U.gv * U.X * (U.p rsA 0 0 * (U.gui * U.gvi * U.Xi))))) + (2 * (U.gu * U.gv * U.X * (U.p rsA 0 0 * (U.gui * U.gvi * U.Xi))))) * (dk hΩ 0 (U.X * (U.p asA 0 0 * U.Xi))))))))) - ((U.s ^ 2) * ((dk hΩ 0 U.X) * (dk hΩ 0 (U.gu * U.gv * U.X * (U.p ptA 0 0 * (U.gui * U.gvi * U.Xi))))))) - ((((((U.s ^ 2) * ((dk hΩ 0 (U.X * (U.p GttA 0 0 * U.Xi))) * (dk hΩ 0 (U.gu * U.gv * U.X * (U.p NttA 0 0 * (U.gui * U.gvi * U.Xi)))))) + ((2 * ((U.s ^ 2) * U.s)) * (((dk hΩ 0 (U.X * (U.p GtpA 0 0 * U.Xi))) * ((U.s * (dk hΩ 0 (U.gu * U.gv * U.X * (U.p NtpA 0 0 * (U.gui * U.gvi * U.Xi))))) + (2 * (U.gu * U.gv * U.X * (U.p NtpA 0 0 * (U.gui * U.gvi * U.Xi)))))) + ((dk hΩ 0 (U.X * (U.p GtsA 0 0 * U.Xi))) * ((U.s * (dk hΩ 0 (U.gu * U.gv * U.X * (U.p NtsA 0 0 * (U.gui * U.gvi * U.Xi))))) + (2 * (U.gu * U.gv * U.X * (U.p NtsA 0 0 * (U.gui * U.gvi * U.Xi))))))))) + (((U.s * (dk hΩ 0 (U.s * U.s * U.X * (U.p GppA 0 0 * (U.si * U.si * U.Xi))))) - (2 * (U.s * U.s * U.X * (U.p GppA 0 0 * (U.si * U.si * U.Xi))))) * ((U.s * (dk hΩ 0 (U.gu * U.gv * U.X * (U.p NppA 0 0 * (U.gui * U.gvi * U.Xi))))) + (2 * (U.gu * U.gv * U.X * (U.p NppA 0 0 * (U.gui * U.gvi * U.Xi))))))) + (((U.s * (dk hΩ 0 (U.s * U.s * U.X * (U.p GssA 0 0 * (U.si * U.si * U.Xi))))) - (2 * (U.s * U.s * U.X * (U.p GssA 0 0 * (U.si * U.si * U.Xi))))) * ((U.s * (dk hΩ 0 (U.gu * U.gv * U.X * (U.p NssA 0 0 * (U.gui * U.gvi * U.Xi))))) + (2 * (U.gu * U.gv * U.X * (U.p NssA 0 0 * (U.gui * U.gvi * U.Xi))))))) + (2 * (((U.s * (dk hΩ 0 (U.s * U.s * U.X * (U.p GpsA 0 0 * (U.si * U.si * U.Xi))))) - (2 * (U.s * U.s * U.X * (U.p GpsA 0 0 * (U.si * U.si * U.Xi))))) * ((U.s * (dk hΩ 0 (U.gu * U.gv * U.X * (U.p NpsA 0 0 * (U.gui * U.gvi * U.Xi))))) + (2 * (U.gu * U.gv * U.X * (U.p NpsA 0 0 * (U.gui * U.gvi * U.Xi)))))))))) + ((U.gu * U.gv) * (((((((2 * ((U.s ^ 2) * U.gu2)) + (16 * U.gu)) - (12 * (U.s * U.gu1))) * (U.X * U.X)) + ((5 * ((U.s ^ 2) * U.gu1)) * (U.X * (dk hΩ 0 U.X)))) - (((U.s ^ 2) * U.gu) * ((dk hΩ 0 U.X) * (dk hΩ 0 U.X)))) + ((4 * ((U.s ^ 2) * U.gu)) * (U.X * (dk hΩ 0 (dk hΩ 0 U.X))))))) - ((U.gv * (((2 * (U.s * ((U.s * ((dk hΩ 1 (U.gu * U.gv * U.X * (U.p rtA 0 0 * (U.gui * U.gvi * U.Xi)))) * (dk hΩ 1 (U.X * (U.p atA 0 0 * U.Xi))))) + ((U.s ^ 2) * ((((U.s * (dk hΩ 1 (U.gu * U.gv * U.X * (U.p rpA 0 0 * (U.gui * U.gvi * U.Xi))))) + ((-2) * (U.gu * U.gv * U.X * (U.p rpA 0 0 * (U.gui * U.gvi * U.Xi))))) * (dk hΩ 1 (U.X * (U.p apA 0 0 * U.Xi)))) + (((U.s * (dk hΩ 1 (U.gu * U.gv * U.X * (U.p rsA 0 0 * (U.gui * U.gvi * U.Xi))))) + ((-2) * (U.gu * U.gv * U.X * (U.p rsA 0 0 * (U.gui * U.gvi * U.Xi))))) * (dk hΩ 1 (U.X * (U.p asA 0 0 * U.Xi))))))))) - ((U.s ^ 2) * ((dk hΩ 1 U.X) * (dk hΩ 1 (U.gu * U.gv * U.X * (U.p ptA 0 0 * (U.gui * U.gvi * U.Xi))))))) - ((((((U.s ^ 2) * ((dk hΩ 1 (U.X * (U.p GttA 0 0 * U.Xi))) * (dk hΩ 1 (U.gu * U.gv * U.X * (U.p NttA 0 0 * (U.gui * U.gvi * U.Xi)))))) + ((2 * ((U.s ^ 2) * U.s)) * (((dk hΩ 1 (U.X * (U.p GtpA 0 0 * U.Xi))) * ((U.s * (dk hΩ 1 (U.gu * U.gv * U.X * (U.p NtpA 0 0 * (U.gui * U.gvi * U.Xi))))) + ((-2) * (U.gu * U.gv * U.X * (U.p NtpA 0 0 * (U.gui * U.gvi * U.Xi)))))) + ((dk hΩ 1 (U.X * (U.p GtsA 0 0 * U.Xi))) * ((U.s * (dk hΩ 1 (U.gu * U.gv * U.X * (U.p NtsA 0 0 * (U.gui * U.gvi * U.Xi))))) + ((-2) * (U.gu * U.gv * U.X * (U.p NtsA 0 0 * (U.gui * U.gvi * U.Xi))))))))) + (((U.s * (dk hΩ 1 (U.s * U.s * U.X * (U.p GppA 0 0 * (U.si * U.si * U.Xi))))) - ((-2) * (U.s * U.s * U.X * (U.p GppA 0 0 * (U.si * U.si * U.Xi))))) * ((U.s * (dk hΩ 1 (U.gu * U.gv * U.X * (U.p NppA 0 0 * (U.gui * U.gvi * U.Xi))))) + ((-2) * (U.gu * U.gv * U.X * (U.p NppA 0 0 * (U.gui * U.gvi * U.Xi))))))) + (((U.s * (dk hΩ 1 (U.s * U.s * U.X * (U.p GssA 0 0 * (U.si * U.si * U.Xi))))) - ((-2) * (U.s * U.s * U.X * (U.p GssA 0 0 * (U.si * U.si * U.Xi))))) * ((U.s * (dk hΩ 1 (U.gu * U.gv * U.X * (U.p NssA 0 0 * (U.gui * U.gvi * U.Xi))))) + ((-2) * (U.gu * U.gv * U.X * (U.p NssA 0 0 * (U.gui * U.gvi * U.Xi))))))) + (2 * (((U.s * (dk hΩ 1 (U.s * U.s * U.X * (U.p GpsA 0 0 * (U.si * U.si * U.Xi))))) - ((-2) * (U.s * U.s * U.X * (U.p GpsA 0 0 * (U.si * U.si * U.Xi))))) * ((U.s * (dk hΩ 1 (U.gu * U.gv * U.X * (U.p NpsA 0 0 * (U.gui * U.gvi * U.Xi))))) + ((-2) * (U.gu * U.gv * U.X * (U.p NpsA 0 0 * (U.gui * U.gvi * U.Xi)))))))))) + ((U.gu * U.gv) * (((((((2 * ((U.s ^ 2) * U.gv2)) + (16 * U.gv)) - ((-12) * (U.s * U.gv1))) * (U.X * U.X)) + ((5 * ((U.s ^ 2) * U.gv1)) * (U.X * (dk hΩ 1 U.X)))) - (((U.s ^ 2) * U.gv) * ((dk hΩ 1 U.X) * (dk hΩ 1 U.X)))) + ((4 * ((U.s ^ 2) * U.gv)) * (U.X * (dk hΩ 1 (dk hΩ 1 U.X)))))))) = 0 := by
  have h := z_Ctr U.x
  rw [idn_Ctr] at h
  simp only [E.ev, Int.cast_ofNat, Int.cast_neg, Int.cast_one, Int.cast_zero, U.pev, U.eX, U.es, U.es2, U.egu, U.egv, U.egu1, U.egv1, U.egu2, U.egv2] at h
  simp only [U.cX, U.cg, U.cs2, U.cs, U.cy]
  try simp only [← U.eX, U.pu0, U.pu1, U.pv0, U.pv1]
  try simp only [U.eX]
  linear_combination h
/-- The solution given by the polynomials. -/
noncomputable def sol : Sol hΩ :=
  { X := U.X, s := U.s, gu := U.gu, gv := U.gv, gu1 := U.gu1, gv1 := U.gv1, gu2 := U.gu2, gv2 := U.gv2, A0 := (U.p atA 0 0 * U.Xi), A1 := (U.p apA 0 0 * U.Xi), A2 := (U.p asA 0 0 * U.Xi), B0 := (U.p btA 0 0 * (U.Xi * U.si)), B1 := (U.p bpA 0 0 * U.Xi), B2 := (U.p bsA 0 0 * U.Xi), G00 := (U.p GttA 0 0 * U.Xi), G01 := (U.p GtpA 0 0 * U.Xi), G02 := (U.p GtsA 0 0 * U.Xi), G11 := (U.p GppA 0 0 * (U.si * U.si * U.Xi)), G12 := (U.p GpsA 0 0 * (U.si * U.si * U.Xi)), G22 := (U.p GssA 0 0 * (U.si * U.si * U.Xi)), k00 := (U.p NttA 0 0 * (U.gui * U.gvi * U.Xi)), k01 := (U.p NtpA 0 0 * (U.gui * U.gvi * U.Xi)), k02 := (U.p NtsA 0 0 * (U.gui * U.gvi * U.Xi)), k11 := (U.p NppA 0 0 * (U.gui * U.gvi * U.Xi)), k12 := (U.p NpsA 0 0 * (U.gui * U.gvi * U.Xi)), k22 := (U.p NssA 0 0 * (U.gui * U.gvi * U.Xi)), r0 := (U.p rtA 0 0 * (U.gui * U.gvi * U.Xi)), r1 := (U.p rpA 0 0 * (U.gui * U.gvi * U.Xi)), r2 := (U.p rsA 0 0 * (U.gui * U.gvi * U.Xi)), Y01 := (U.p ytpA 0 0 * U.Xi), Y02 := (U.p ytsA 0 0 * U.Xi), Y12 := (U.p ypsA 0 0 * (U.Xi * U.si)), Y21 := (U.p yspA 0 0 * (U.Xi * U.si)), Yd1 := (U.p yd1A 0 0 * (U.Xi * U.si)), Yd2 := (U.p yd2A 0 0 * (U.Xi * U.si * U.si)), Y10 := (U.p yptA 0 0 * (U.Xi * U.si * U.si)), Y20 := (U.p ystA 0 0 * (U.Xi * U.si * U.si)), pp := (U.p ptA 0 0 * (U.gui * U.gvi * U.Xi)), be := (U.p beA 0 0 * (U.Xi * U.si)),
    Xi := U.Xi, si := U.si, gui := U.gui, gvi := U.gvi, hX := U.mX, hs := U.ms, hgu := U.mgu, hgv := U.mgv,
    s0 := U.f_s0, s1 := U.f_s1, gu0 := U.f_gu0, guv := U.f_guv, gu10 := U.f_gu10, gu1v := U.f_gu1v, gv0 := U.f_gv0, gvu := U.f_gvu, gv10 := U.f_gv10, gv1u := U.f_gv1u, quart := U.f_quart, e_inv01 := U.f_inv01, e_inv02 := U.f_inv02, e_inv00 := U.f_inv00, e_inv11 := U.f_inv11, e_inv12 := U.f_inv12, e_inv10 := U.f_inv10, e_inv21 := U.f_inv21, e_inv22 := U.f_inv22, e_inv20 := U.f_inv20, e_r1 := U.f_r1, e_r2 := U.f_r2, e_r0 := U.f_r0, e_adj0 := U.f_adj0, e_adj1 := U.f_adj1, e_adj2 := U.f_adj2, e_max1v := U.f_max1v, e_max2v := U.f_max2v, e_max0v := U.f_max0v, e_ytpv := U.f_ytpv, e_ytsv := U.f_ytsv, e_ypsv := U.f_ypsv, e_yspv := U.f_yspv, e_yd1v := U.f_yd1v, e_yptv := U.f_yptv, e_ystv := U.f_ystv, e_yd2v := U.f_yd2v, e_max1u := U.f_max1u, e_max2u := U.f_max2u, e_max0u := U.f_max0u, e_ytpu := U.f_ytpu, e_ytsu := U.f_ytsu, e_ypsu := U.f_ypsu, e_yspu := U.f_yspu, e_yd1u := U.f_yd1u, e_yptu := U.f_yptu, e_ystu := U.f_ystu, e_yd2u := U.f_yd2u, e_pt := U.f_pt, e_be := U.f_be, e_Cuv := U.f_Cuv, e_Ctl := U.f_Ctl, e_Ctr := U.f_Ctr }
end Un
end Sm
end Ring5
