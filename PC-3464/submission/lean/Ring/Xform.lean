import Ring.Id.Xf
import Ring.Decomp
/-! Closed form of the polynomial `X`. -/
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
namespace Ring5
theorem Xf_eq (y : Fin 7 → ℝ) (hm : 1 - y 3 ≠ 0) (z : ℝ) (hz : z ^ 2 = y 2) :
    XA.d.ev 0 0 y / (y 3 - 1) = p16 (1 - y 0) (1 - y 1) (2 * y 3 / (1 - y 3)) (y 4 * (1 - y 3)) (y 5) (y 6) z
      (4 * ((1 - y 3) ^ 2 - y 3 ^ 2 * y 2) / (1 - y 3) ^ 2) (4 * (y 4 ^ 2 * (y 2 - 4) * ((1 - y 3) ^ 2 - y 3 ^ 2 * y 2))) / 16 := by
  have h := z_Xf y
  simp only [id_Xf, E.ev, Int.cast_ofNat, Int.cast_one] at h
  have hm' : y 3 - 1 ≠ 0 := fun e => hm (by linarith)
  rw [div_eq_iff hm']
  have hzz : z * z = y 2 := by rw [← hz]; ring
  generalize XA.d.ev 0 0 y = X at h ⊢
  generalize y 2 = w at h hzz ⊢
  generalize y 4 = q at h ⊢
  generalize y 5 = c at h ⊢
  generalize y 6 = b at h ⊢
  generalize y 0 = u at h ⊢
  generalize y 1 = v at h ⊢
  obtain ⟨s, rfl⟩ : ∃ s, u = 1 - s := ⟨1 - u, by ring⟩
  obtain ⟨t, rfl⟩ : ∃ t, v = 1 - t := ⟨1 - v, by ring⟩
  obtain ⟨n, hn⟩ : ∃ n, n = 1 - y 3 := ⟨_, rfl⟩
  have hm1 : y 3 = 1 - n := by linarith
  rw [hm1] at h hm ⊢
  clear hm' hm1 hn
  rw [show (1 : ℝ) - (1 - n) = n by ring] at h hm ⊢
  rw [show (1 : ℝ) - (1 - s) = s by ring, show (1 : ℝ) - (1 - t) = t by ring] at h ⊢
  have k : (0 : ℝ) = 2 * X + n * p16 s t (2 * (1 - n) / n) (q * n) c b z (4 * (n ^ 2 - (1 - n) ^ 2 * w) / n ^ 2) (4 * (q ^ 2 * (w - 4) * (n ^ 2 - (1 - n) ^ 2 * w))) / 8 := by
    refine h.symm.trans ?_
    unfold p16
    rw [hzz]
    field_simp
    ring
  linear_combination -(1 / 2) * k
end Ring5
