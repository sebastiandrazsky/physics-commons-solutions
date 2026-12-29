import KerrSource.Core.Formal.NextOrder

/-! # The formal solution exists -/

open Polynomial

namespace KerrPerfectFluid

variable [Spin]

namespace ExA

noncomputable section

/-- The coefficients of order `< n` agree. -/
def SameTo (w w' : St) (n : ℕ) : Prop := ∀ k < n, PowerSeries.coeff k w.ch = PowerSeries.coeff k w'.ch ∧
    PowerSeries.coeff k w.al = PowerSeries.coeff k w'.al ∧ PowerSeries.coeff k w.bs = PowerSeries.coeff k w'.bs ∧
    PowerSeries.coeff k w.ks = PowerSeries.coeff k w'.ks ∧ PowerSeries.coeff k w.vs = PowerSeries.coeff k w'.vs ∧
    PowerSeries.coeff k w.Xs = PowerSeries.coeff k w'.Xs ∧ PowerSeries.coeff k w.rr = PowerSeries.coeff k w'.rr ∧
    PowerSeries.coeff k w.hh = PowerSeries.coeff k w'.hh ∧ PowerSeries.coeff k w.E = PowerSeries.coeff k w'.E ∧
    PowerSeries.coeff k w.be = PowerSeries.coeff k w'.be ∧ PowerSeries.coeff k w.th = PowerSeries.coeff k w'.th

theorem SameTo.trans' {w w' w'' : St} {n : ℕ} (h : SameTo w w' n) (h' : SameTo w' w'' n) : SameTo w w'' n := fun k hk => by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ := h k hk
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11⟩ := h' k hk
  exact ⟨a1.trans b1, a2.trans b2, a3.trans b3, a4.trans b4, a5.trans b5, a6.trans b6, a7.trans b7, a8.trans b8, a9.trans b9,
    a10.trans b10, a11.trans b11⟩

theorem coeff_pert {α : Type} [CommSemiring α] (F : Mu α) (d : α) {k n : ℕ} (h : k < n) :
    PowerSeries.coeff k F = PowerSeries.coeff k (F + mu ^ n * K0 d) := by
  rw [map_add, mu, PowerSeries.coeff_X_pow_mul', if_neg (by omega), add_zero]

theorem same_pert (w : St) (n : ℕ) (d : Dt) : SameTo w (w.pert n d) n := fun k hk =>
  ⟨coeff_pert _ _ hk, coeff_pert _ _ hk, coeff_pert _ _ hk, coeff_pert _ _ hk, coeff_pert _ _ hk, coeff_pert _ _ hk, coeff_pert _ _ hk,
   coeff_pert _ _ hk, coeff_pert _ _ hk, coeff_pert _ _ hk, coeff_pert _ _ hk⟩

theorem over_of_same {t : ℝ} {b : Base t} {w w' : St} (h : SameTo w w' 1) (ho : w.Over b) : w'.Over b := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ := h 0 one_pos
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11⟩ := ho
  exact ⟨a1 ▸ b1, a2 ▸ b2, a3 ▸ b3, a4 ▸ b4, a5 ▸ b5, a6 ▸ b6, a7 ▸ b7, a8 ▸ b8, a9 ▸ b9, a10 ▸ b10, a11 ▸ b11⟩

theorem base_over {t : ℝ} (b : Base t) : b.st.Over b :=
  ⟨PowerSeries.coeff_zero_C _, PowerSeries.coeff_zero_C _, map_zero _, map_zero _, PowerSeries.coeff_zero_C _, PowerSeries.coeff_zero_C _, rfl,
    PowerSeries.coeff_zero_C _, map_zero _, map_zero _, PowerSeries.coeff_zero_C _⟩

theorem mk_co {α : Type} [Semiring α] (f : ℕ → Mu α) (k : ℕ) :
    PowerSeries.coeff k (PowerSeries.mk fun k => PowerSeries.coeff k (f k)) = PowerSeries.coeff k (f k) := PowerSeries.coeff_mk _ _

/-- The formal solution exists; see `formal_exists`. -/
theorem formal_exists' {t : ℝ} (ht : Analytic.IsT1 t) (b : Base t) (hb : b.Lead) : ∃ w : St, w.Over b ∧ ∀ n, w.Sol t n := by
  let P : ℕ → St → Prop := fun n w => w.Over b ∧ w.Sol t (n + 1)
  have st : ∀ n (x : {w // P n w}), ∃ y : {w // P (n + 1) w}, SameTo x.1 y.1 (n + 1) := fun n x => by
    obtain ⟨d, hd⟩ := sol_step ht b x.1 x.2.1 (n + 1) n.succ_pos x.2.2
    have s := same_pert x.1 (n + 1) d
    exact ⟨⟨_, over_of_same (fun k hk => s k (by omega)) x.2.1, hd⟩, s⟩
  choose f hf using st
  let s : (n : ℕ) → {w // P n w} := fun n => Nat.rec ⟨b.st, base_over b, base_sol b hb⟩ (fun n x => f n x) n
  have hs : ∀ n, SameTo (s n).1 (s (n + 1)).1 (n + 1) := fun n => hf n (s n)
  have hst : ∀ n m, SameTo (s n).1 (s (n + m)).1 (n + 1) := fun n m => by
    induction m with
    | zero => exact fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    | succ m ih => exact ih.trans' fun k hk => hs (n + m) k (by omega)
  let U : St := ⟨PowerSeries.mk fun k => PowerSeries.coeff k (s k).1.ch, PowerSeries.mk fun k => PowerSeries.coeff k (s k).1.al, PowerSeries.mk fun k => PowerSeries.coeff k (s k).1.bs,
    PowerSeries.mk fun k => PowerSeries.coeff k (s k).1.ks, PowerSeries.mk fun k => PowerSeries.coeff k (s k).1.vs, PowerSeries.mk fun k => PowerSeries.coeff k (s k).1.Xs, PowerSeries.mk fun k => PowerSeries.coeff k (s k).1.rr,
    PowerSeries.mk fun k => PowerSeries.coeff k (s k).1.hh, PowerSeries.mk fun k => PowerSeries.coeff k (s k).1.E, PowerSeries.mk fun k => PowerSeries.coeff k (s k).1.be, PowerSeries.mk fun k => PowerSeries.coeff k (s k).1.th⟩
  have hU : ∀ n, SameTo (s n).1 U (n + 1) := fun n k hk => by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 hk)
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ := hst k m k (Nat.lt_succ_self k)
    exact ⟨a1.symm.trans (mk_co (fun k => (s k).1.ch) k).symm, a2.symm.trans (mk_co (fun k => (s k).1.al) k).symm, a3.symm.trans (mk_co (fun k => (s k).1.bs) k).symm, a4.symm.trans (mk_co (fun k => (s k).1.ks) k).symm,
      a5.symm.trans (mk_co (fun k => (s k).1.vs) k).symm, a6.symm.trans (mk_co (fun k => (s k).1.Xs) k).symm, a7.symm.trans (mk_co (fun k => (s k).1.rr) k).symm, a8.symm.trans (mk_co (fun k => (s k).1.hh) k).symm,
      a9.symm.trans (mk_co (fun k => (s k).1.E) k).symm, a10.symm.trans (mk_co (fun k => (s k).1.be) k).symm, a11.symm.trans (mk_co (fun k => (s k).1.th) k).symm⟩
  refine ⟨U, over_of_same (hU 0) (s 0).2.1, fun n => ?_⟩
  cases n with
  | zero => exact { sym := fun k hk => absurd hk (by omega), chS := fun k hk => absurd hk (by omega), bsS := fun k hk => absurd hk (by omega),
                    int := fun K hK k hk => absurd hk (by omega), bdy := fun K hK k hk => absurd hk (by omega),
                    bch := fun k hk => absurd hk (by omega) }
  | succ n => exact sol_local t (s n).1 U (n + 1) (hU n) (s n).2.2

end

end ExA

end KerrPerfectFluid
