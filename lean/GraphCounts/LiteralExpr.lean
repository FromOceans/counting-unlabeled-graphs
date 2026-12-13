import GraphCounts.PreparedProfile

/-! Scalar expressions split into precomputed constants and run-time gates.
The sum of both charges agrees exactly with the numerical trace. -/
namespace GraphCounts.Register
open Arithmetic

inductive Formula (ι : Type) where
  | input (i : ι)
  | const (s : Scalar)
  | op (o : Op) (x y : Formula ι)

namespace Formula
variable {ι : Type}

def emit : Formula ι → Code ι Unit
  | input i => Code.get i
  | const s => Code.lit s.val
  | op o x y => Code.binary o x.emit y.emit

def fee : Formula ι → ℕ
  | input _ => 0
  | const s => cost s.log
  | op _ x y => x.fee+y.fee

def eval (v : ι → ℕ) : Formula ι → Scalar
  | input i => Scalar.lit (v i)
  | const s => s
  | op o x y => Scalar.bin o (eval v x) (eval v y)

theorem split_cost (v : ι → ℕ) (e : Formula ι) :
    e.emit.out v = (eval v e).val ∧
    e.fee + e.emit.costAt v = cost (eval v e).log := by
  induction e with
  | input i => exact ⟨rfl,rfl⟩
  | const s => exact ⟨rfl,Nat.add_zero _⟩
  | op o x y a b =>
    simp only [emit,eval,fee,Code.binary_out,Code.binary_cost,a.1,b.1,Scalar.bin,Event.out]
    refine ⟨trivial,?_⟩
    rw [show ∀ (u : Event) (l : List Event), cost (u::l) = u.cost + cost l from
      fun _ _ => rfl,Scalar.cost_append,← a.2,← b.2]
    omega

theorem fee_le (v : ι → ℕ) (e : Formula ι) : e.fee ≤ cost (eval v e).log :=
  (Nat.le_add_right _ _).trans (split_cost v e).2.le

end Formula
end GraphCounts.Register
