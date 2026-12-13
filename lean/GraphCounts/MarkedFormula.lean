import GraphCounts.LiteralExpr

/-! Constants for marked digits and the final restoration of a coefficient. -/
namespace GraphCounts.Register.Formula
open Arithmetic Arithmetic.Scalar

def block (p : Mark.Plan) (h : ℕ) (i : Fin (p.B+1)) : Formula (Fin (p.B+1)) :=
  let N := p.N i
  let C := p.C i
  let a := bin .mul (fact (lit p.S)) (Scalar.shift (anchor (lit p.d) (lit p.B)))
  let b := bin .mul (bin .mul a (power (lit p.d) (lit C))) (fact (lit C))
  let k := bin .mul b (Scalar.shift (bin .mul (lit p.H) (lit C)))
  let den := bin .mul (fact (lit N)) (Scalar.shift (anchor (lit p.d) (lit C)))
  let radix := Scalar.shift (lit C)
  let offset := power radix (bin .sub (lit p.H) (lit h))
  op .mod (op .div (op .div (op .mul (const k) (.input i)) (const den))
    (const offset)) (const radix)

theorem block_code (p : Mark.Plan) (h : ℕ) (i : Fin (p.B+1)) :
    (block p h i).emit = Code.blockCode p h i := rfl

theorem block_eval (p : Mark.Plan) (h : ℕ) (i : Fin (p.B+1)) (v : Fin (p.B+1) → ℕ) :
    eval v (block p h i) = blockAt p h i (v i) := rfl

def restore (p : Mark.Plan) (b h : ℕ) : Formula (Fin (p.B+1)) :=
  let n := lit p.n
  let c := lit p.c
  let d := lit p.d
  let r := bin .sub c (lit b)
  let k := fact (bin .sub n (bin .mul d r))
  let u := anchor d (lit b)
  let z := bin .mul (lit h) (lit b)
  let e := bin .add (bin .sub (anchor d (lit p.B)) u) z
  let t := bin .mul (fact (lit b)) (bin .div (fact (lit p.S)) k)
  let m := bin .mul (bin .mul t (power d (lit b))) (Scalar.shift e)
  let y := if hb : b < p.B+1 then Formula.input (⟨b,hb⟩ : Fin (p.B+1)) else const (lit 0)
  let num := op .mul (const (bin .mul (fact n) (Scalar.shift (anchor d c)))) (op .div y (const m))
  let j := bin .mul k (bin .mul (power d r) (fact r))
  let den := bin .mul j (Scalar.shift (bin .add u (bin .mul (lit h) r)))
  op .div num (const den)

theorem restore_code (p : Mark.Plan) (b h : ℕ) :
    (restore p b h).emit = Code.restoreCode p b h := by
  unfold restore Code.restoreCode
  split <;> rfl

theorem restore_eval (p : Mark.Plan) (b h : ℕ) (hb : b ≤ p.B) (v : Fin (p.B+1) → ℕ) :
    eval v (restore p b h) = restoreRun p b h (v ⟨b,Nat.lt_succ_of_le hb⟩) := by
  simp only [restore,dif_pos (Nat.lt_succ_of_le hb)]
  rfl

end GraphCounts.Register.Formula
