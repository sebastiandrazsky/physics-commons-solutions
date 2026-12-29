import Ring.Refl
import Lean
/-! `polydata X := "..."` turns a nested list of numbers, written as text, into a definition `X : Ring5.Data`.
Text: nested lists in `u v q c b w`; an entry `p-n` gives a polynomial in `m`: base `2^64` digits of `p` minus those of `n`. -/
namespace Ring5
open Lean Elab Command

private def natLit (n : Nat) : Expr := .lit (.natVal n)
private def pairTy : Expr := mkApp2 (.const ``Prod [0, 0]) (.const ``Nat []) (.const ``Nat [])
private def ty : Nat → Expr
  | 0 => pairTy
  | n + 1 => .app (.const ``List [0]) (ty n)
private def leaf (t : String) : Nat × Nat :=
  match t.splitOn "-" with
  | [a] => (a.toNat!, 0)
  | ["", b] => (0, b.toNat!)
  | [a, b] => (a.toNat!, b.toNat!)
  | _ => (0, 0)
/-- Base `2^64` digits to base `2^96` digits. -/
private partial def rebase (n : Nat) (k : Nat) (acc : Nat) : Nat :=
  if n == 0 then acc else rebase (n >>> 64) (k + 1) (acc + ((n % 2 ^ 64) <<< (96 * k)))
/-- Reads the entries for `w^0, w^1, …` up to the closing bracket. -/
private partial def rdLeaf (k p n : Nat) : List String → Option ((Nat × Nat) × List String)
  | ")" :: r => some ((p, n), r)
  | t :: r => let l := leaf t; rdLeaf (k + 1) (p + (rebase l.1 0 0) <<< (1632 * k)) (n + (rebase l.2 0 0) <<< (1632 * k)) r
  | [] => none
private partial def parse : Nat → Nat → List String → Option (Expr × Nat × List String)
  | 0, c, "(" :: r =>
    match rdLeaf 0 0 0 r with
    | some ((p, n), r) =>
      -- serial numbers in the lowest digit
      let p' := if p == 0 then 0 else p <<< 96 + (2 * c + 1)
      let n' := if n == 0 then 0 else n <<< 96 + (2 * c + 2)
      some (mkApp4 (.const ``Prod.mk [0, 0]) (.const ``Nat []) (.const ``Nat []) (natLit p') (natLit n'), c + 1, r)
    | none => none
  | n + 1, c, "(" :: r => go n #[] c r
  | _, _, _ => none
where go (n : Nat) (acc : Array Expr) (c : Nat) : List String → Option (Expr × Nat × List String)
  | ")" :: r => some (acc.foldr (fun a l => mkApp3 (.const ``List.cons [0]) (ty n) a l) (.app (.const ``List.nil [0]) (ty n)), c, r)
  | r => match parse n c r with
    | some (e, c', r') => go n (acc.push e) c' r'
    | none => none

elab "polydata " id:ident ser:num " := " s:str : command => do
  let name := (← getCurrNamespace) ++ id.getId
  match parse 5 (ser.getNat * 100000) (s.getString.splitOn " ") with
  | some (e, _, []) =>
    liftCoreM <| addDecl <| .defnDecl { name, levelParams := [], type := .const ``Data [], value := e, hints := .abbrev, safety := .safe }
  | _ => throwError "polydata: cannot read the text"
end Ring5
