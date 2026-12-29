import Ring.Refl
import Lean
/-! Assembly of the grid checks. -/
namespace Ring5
/-- The values `k, -k, …, 1, -1, 0` as pairs (absolute value, sign). -/
noncomputable def bls (k : ℕ) : List (ℕ × Bool) := Nat.rec [(0, false)] (fun k ih => (Nat.succ k, false) :: (Nat.succ k, true) :: ih) k
theorem bls_mem (k : ℕ) (b : ℤ) (h : b.natAbs ≤ k) : (b.natAbs, decide (b < 0)) ∈ bls k := by
  induction k with
  | zero =>
    have : b = 0 := by omega
    subst this; simp [bls]
  | succ k ih =>
    show _ ∈ (Nat.succ k, false) :: (Nat.succ k, true) :: bls k
    by_cases h1 : b.natAbs ≤ k
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (ih h1))
    · have h2 : b.natAbs = Nat.succ k := by omega
      by_cases h3 : b < 0
      · rw [h2, decide_eq_true h3]; simp
      · rw [h2, decide_eq_false h3]; simp
theorem E.zl_nil {e : E} {D1 D2 a c} : e.zl D1 D2 a c [] = true := rfl
theorem E.zl_cons {e : E} {D1 D2 a c b l} (h : e.zr D1 D2 a c b = true) (h' : e.zl D1 D2 a c l = true) : e.zl D1 D2 a c (b :: l) = true := by
  show (and (e.zr D1 D2 a c b) (e.zl D1 D2 a c l)) = true
  rw [h, h']; rfl
/-- Rows of the grid: `q = a`, `c = 0, 1, -1, 2, -2`. -/
structure E.Row (e : E) (D1 D2 k a : ℕ) : Prop where
  c0 : e.zl D1 D2 (a, false) (0, false) (bls k) = true
  c1 : e.zl D1 D2 (a, false) (1, false) (bls k) = true
  c2 : e.zl D1 D2 (a, false) (1, true) (bls k) = true
  c3 : e.zl D1 D2 (a, false) (2, false) (bls k) = true
  c4 : e.zl D1 D2 (a, false) (2, true) (bls k) = true
theorem E.done {e : E} {D1 D2 k : ℕ} (hk : 1 ≤ k) (hs : e.sz D1 D2 k = true) (hp : e.pc = true)
    (h0 : e.Row D1 D2 k 0) (h1 : e.Row D1 D2 k 1) (h2 : e.Row D1 D2 k 2) (h3 : e.Row D1 D2 k 3) (h4 : e.Row D1 D2 k 4)
    {R : Type*} [CommRing R] (x : Fin 7 → R) : e.ev x = 0 := by
  refine E.sound' hk hs hp (fun a c b ha ha' hc hb => ?_) x
  have hrow : ∀ {n : ℕ}, e.Row D1 D2 k n → e.zr D1 D2 (n, false) (c.natAbs, decide (c < 0)) (b.natAbs, decide (b < 0)) = true := by
    intro n r
    have hm := bls_mem k b hb
    have : c = 0 ∨ c = 1 ∨ c = -1 ∨ c = 2 ∨ c = -2 := by omega
    rcases this with h | h | h | h | h <;> subst h
    · exact E.zl_mem r.c0 _ hm
    · exact E.zl_mem r.c1 _ hm
    · exact E.zl_mem r.c2 _ hm
    · exact E.zl_mem r.c3 _ hm
    · exact E.zl_mem r.c4 _ hm
  have : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 := by omega
  rcases this with h | h | h | h | h <;> subst h
  · exact hrow h0
  · exact hrow h1
  · exact hrow h2
  · exact hrow h3
  · exact hrow h4
end Ring5

namespace Ring5
open Lean Elab Command Term Meta
/-- `kcheck n : b` adds the theorem `n : b = true` with proof `Eq.refl true`; the kernel evaluates `b`. -/
elab "kcheck " id:ident " : " t:term : command => do
  let name := (← getCurrNamespace) ++ id.getId
  let b ← liftTermElabM do
    let e ← elabTermEnsuringType t (some (.const ``Bool []))
    synthesizeSyntheticMVarsNoPostponing
    instantiateMVars e
  let ty := mkApp3 (.const ``Eq [1]) (.const ``Bool []) b (.const ``Bool.true [])
  let pf := mkApp2 (.const ``Eq.refl [1]) (.const ``Bool []) (.const ``Bool.true [])
  liftCoreM <| addDecl <| .thmDecl { name, levelParams := [], type := ty, value := pf }
/-- Prints the memory in use (Linux). -/
elab "#mem" : command => do
  let s ← IO.FS.readFile "/proc/self/status"
  let l := (s.splitOn "\n").filter fun x => x.startsWith "VmRSS" || x.startsWith "VmHWM" || x.startsWith "RssAnon"
  logInfo m!"{l}"
end Ring5
