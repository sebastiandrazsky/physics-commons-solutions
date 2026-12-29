import KerrSource.Analysis.Conformal
import KerrSource.Analysis.Germs
import KerrSource.Bridge.FromScaled

/-! `CoreExistence` implies `ScaledExistence`, and so the registered statement. -/

open scoped ContDiff Topology

namespace KerrPerfectFluid

variable [Spin]

noncomputable section

namespace ExB

private theorem bd_mono {C C' : ℝ} (h : C ≤ C') {f : Pt → ℝ} {p : Pt} (hf : Scaled.Bd1 C f p) : Scaled.Bd1 C' f p :=
  ⟨hf.1.trans h, hf.2.1.trans h, hf.2.2.trans h⟩

private theorem germ {c : ℝ} {a : Arr} {f : Pt → ℝ} (h : ∀ p ∈ box c, f p = ev a p) {p : Pt} (hp : p ∈ box c) :
    f =ᶠ[𝓝 p] ev a := Filter.eventually_of_mem ((isOpen_box c).mem_nhds hp) h

theorem scaledExistence_of_core (h : CoreExistence) : ScaledExistence := by
  obtain ⟨C, c, r, e1, hc, hr, he1, H⟩ := h
  obtain ⟨K1, hK1, F1⟩ := field_bd hc
  obtain ⟨K2, hK2, F2⟩ := law_cut hr
  obtain ⟨δ, K3, hδ, hδ1, hK3, F3⟩ := conf_cut hc
  have hc1 : 1 < (1 + c) / 2 := by linarith
  -- one constant for everything
  refine ⟨(K1 + K2 + 2 * K3 + 1) * |C|, δ, e1, hδ, hδ1, he1, fun e he hlt => ?_⟩
  obtain ⟨w, ok, rows⟩ := H e he hlt
  have hC : C ≤ |C| := le_abs_self C
  have hC0 : 0 ≤ |C| := abs_nonneg C
  have k1 : ∀ {x}, x ≤ C → K1 * x ≤ (K1 + K2 + 2 * K3 + 1) * |C| := fun {x} hx =>
    (mul_le_mul_of_nonneg_left (hx.trans hC) (by linarith)).trans (mul_le_mul_of_nonneg_right (by linarith) hC0)
  have k2 : ∀ {x}, x ≤ C → K2 * x ≤ (K1 + K2 + 2 * K3 + 1) * |C| := fun {x} hx =>
    (mul_le_mul_of_nonneg_left (hx.trans hC) (by linarith)).trans (mul_le_mul_of_nonneg_right (by linarith) hC0)
  have k0 : ∀ {x}, x ≤ C → x ≤ (K1 + K2 + 2 * K3 + 1) * |C| := fun {x} hx =>
    (hx.trans hC).trans (le_mul_of_one_le_left hC0 (by linarith))
  have k3 : K3 * (wn1 (2 * c) w.A + wn1 (2 * c) w.A') ≤ (K1 + K2 + 2 * K3 + 1) * |C| := by
    have := mul_le_mul_of_nonneg_left (add_le_add (ok.hA.2.trans hC) (ok.hA'.2.trans hC)) (zero_le_one.trans hK3)
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ K1 + K2 + 1) hC0]
  obtain ⟨u, su, eu, -⟩ := field_cut hc ok.hu.1
  obtain ⟨α, sα, eα, -⟩ := field_cut hc ok.hα.1
  obtain ⟨b, sb, eb, gb⟩ := field_cut hc ok.hb.1
  obtain ⟨k, sk, ek, -⟩ := field_cut hc ok.hk.1
  obtain ⟨χ, sχ, eχ, -⟩ := field_cut hc ok.hχ.1
  obtain ⟨P, Q, sP, sQ, hPQ⟩ := F3 w.A w.A' ok.hA.1 ok.hA'.1
  obtain ⟨L, sL, eL, bL⟩ := F2 w.l ok.hl.1
  obtain ⟨B, sB, eB, bB⟩ := F2 w.B ok.hB.1
  set S : Scaled := ⟨u, α, b, k, χ, P, Q, L, B, w.τ⟩ with hSdef
  have inb : ∀ {p}, p ∈ ball → p ∈ box ((1 + c) / 2) := fun hp => ball_sub hc1 hp
  have rr : ∀ {p}, p ∈ ball → |p.1 * ev w.χ p| < 2 * r / 3 := fun hp => (ok.range _ hp).trans_lt (by linarith)
  have L00 : L 0 = 0 := by
    rw [eL 0 (by simpa using by positivity), ev1, tsum_eq_single 0 (by intro n hn; simp [hn])]
    simp [ok.l0]
  have hc0 : 0 < Scaled.c0 e := mul_pos (Real.sqrt_pos.2 (by positivity)) he
  refine ⟨S, ?_, ?_⟩
  · refine ⟨su, sα, sb, sk, sχ, sP, sQ, sL, sB, L00, k0 ok.hτ, fun s => ?_, fun p => (gb p).trans (k0 ok.hb.2), ?_, ?_, ?_⟩
    · exact ⟨(bL s).1.trans (k2 ok.hl.2), (bL s).2.1.trans (k2 ok.hl.2), (bL s).2.2.trans (k2 ok.hl.2),
        (bB s).1.trans (k2 ok.hB.2), (bB s).2.1.trans (k2 ok.hB.2)⟩
    · intro p h0 h1
      have hp := inb ⟨h0, h1⟩
      have X := F1 _ ok.hχ.1 _ eχ p hp
      exact ⟨bd_mono (k1 ok.hu.2) (F1 _ ok.hu.1 _ eu p hp).1, bd_mono (k1 ok.hα.2) (F1 _ ok.hα.1 _ eα p hp).1,
        bd_mono (k1 ok.hb.2) (F1 _ ok.hb.1 _ eb p hp).1, bd_mono (k1 ok.hk.2) (F1 _ ok.hk.1 _ ek p hp).1,
        bd_mono (k1 ok.hχ.2) X.1, bd_mono (k1 ok.hχ.2) X.2.1, bd_mono (k1 ok.hχ.2) X.2.2⟩
    · intro p h0 h1
      obtain ⟨-, -, b1, b2, -⟩ := hPQ p ⟨h0, h1⟩
      exact ⟨bd_mono k3 b1, bd_mono k3 b2⟩
    · obtain ⟨p, h0, h1, h2⟩ := ok.rot
      have hp : p ∈ ball := ⟨h0.le, h1.le⟩
      refine ⟨p, h0, h1, ?_⟩
      show L (p.1 * χ p) ≠ 0
      rwa [eχ p (inb hp), eL _ (rr hp)]
  · have R' : Rows (S.toData e) := by
      refine rows_congr (d := w.toScaled.toData e) rfl rfl rfl (fun p hp => ?_) (fun p h0 h1 => ?_) (fun p hp => ?_) rows
      · have hb := inb hp
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · filter_upwards [germ eu hb] with x hx
          show e * (x.1 + x.2 ^ 2 - 3) / 2 + e ^ 2 * u x = e * (x.1 + x.2 ^ 2 - 3) / 2 + e ^ 2 * ev w.u x
          rw [hx]
        · filter_upwards [germ eα hb] with x hx
          show e ^ 2 * α x = e ^ 2 * ev w.α x
          rw [hx]
        · filter_upwards [germ eb hb] with x hx
          show e ^ 2 * b x = e ^ 2 * ev w.b x
          rw [hx]
        · filter_upwards [germ ek hb] with x hx
          show e ^ 2 * k x = e ^ 2 * ev w.k x
          rw [hx]
        · filter_upwards [germ eχ hb] with x hx
          show Scaled.c0 e * χ x = Scaled.c0 e * ev w.χ x
          rw [hx]
      · obtain ⟨q1, q2, -⟩ := hPQ p ⟨h0, by simp [h1, hδ.le]⟩
        constructor
        · filter_upwards [q1] with x hx
          show x.2 + e ^ 2 * P x = x.2 + e ^ 2 * cP w.A w.A' x
          rw [hx]
        · filter_upwards [q2] with x hx
          show 1 + e ^ 2 * Q x = 1 + e ^ 2 * cQ w.A w.A' x
          rw [hx]
      · refine law_congr (S := w.toScaled) (S' := S) he rfl (R := 2 * r / 3) (fun x hx => eL x hx) (fun x hx => eB x hx) ?_
        have : (w.toScaled.toData e).ψ p = Scaled.c0 e * (p.1 * ev w.χ p) := by
          show p.1 * (Scaled.c0 e * ev w.χ p) = _
          ring
        rw [this, abs_mul, abs_of_pos hc0]
        exact mul_lt_mul_of_pos_left (rr hp) hc0
    have cr : ∀ p : Pt, 0 ≤ p.1 → |p.1 + p.2 ^ 2 - 1| < δ →
        2 * dy (S.toData e).P p = -dz (S.toData e).Q p ∧
          (S.toData e).Q p + 2 * p.1 * dy (S.toData e).Q p = dz (S.toData e).P p := by
      intro p h0 h1
      obtain ⟨-, -, -, -, r1, r2⟩ := hPQ p ⟨h0, h1.le⟩
      exact cr_toData (sP.differentiable (by simp) p) (sQ.differentiable (by simp) p) r1 r2
    exact ⟨R'.eqU, R'.eqω, R'.eqY, R'.eqk, R'.eqψ, fun p h0 h1 => (cr p h0 h1).1, fun p h0 h1 => (cr p h0 h1).2,
      R'.bU, R'.bα, R'.bβ, R'.bk, R'.bχ, R'.bp⟩

/-- **The registered theorem from the core statement.** -/
theorem kerr_of_core (h : CoreExistence) : ∃ s : Source, s.IsKerrSource :=
  kerr_of_scaledExistence' (scaledExistence_of_core h)

end ExB

end

end KerrPerfectFluid
