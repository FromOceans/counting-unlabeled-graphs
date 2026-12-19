import GraphCounts.TapePostprocess
import GraphCounts.StackPoly

/-! Isolate uniform input preparation. Both routines start on unary
input and may leave arbitrary work data outside their output stacks. -/
namespace GraphCounts
open While Binary Mark.Joint

theorem While.VM.inputs_eq (x y : Word) :
    Space.inputs Row.Slot x y = VM.clean x y := by
  funext i
  rcases i with (b|i)
  · cases b <;> rfl
  · cases i <;> rfl

theorem While.VM.supply (p : Stack.Program) (s : Stack.Store) (r : ℕ)
    (b : Stack.serialWork p s ≤ r) :
    ∃ t, Within interpreter (Space.inputs Row.Slot p.pack (Stack.storeBits s)) t (12*r^2) ∧
      t (.inr .r) = p.eval s := by
  rw [inputs_eq]
  exact ⟨_,(interpreter_bound p s).weaken (Nat.mul_le_mul_left 12 (Nat.pow_le_pow_left b 2)),rfl⟩

theorem FiniteDecoder.Postprocess.compose {D : FiniteDecoder} {f r : ℕ → ℕ}
    (h : D.Postprocess f r) (hr : NatPolynomial r)
    (code : StackPoly (fun n => (D.integrated n).1))
    (answers : StackPoly (fun n => graphBits (D.width.eval n))) :
    StackPoly (fun n => (f n).bits) := by
  apply StackPoly.combine code answers VM.interpreter (.inr .r)
    ((NatPolynomial.const 12).mul hr.square)
  intro n
  obtain ⟨e,_,_,b⟩ := h n
  rw [D.integrated_bits,← e,graphBits]
  exact VM.supply _ _ _ b

theorem counting_with_preparation {f : ℕ → ℕ} (h : UnaryCounting f) :
    ∃ D : FiniteDecoder,
      StackPoly (fun n => (D.integrated n).1) →
      StackPoly (fun n => graphBits (D.width.eval n)) →
      TapePoly (fun n => (f n).bits) := by
  obtain ⟨D,r,hr,b⟩ := postprocess_counting h
  exact ⟨D,fun code answers => (b.compose hr code answers).tape⟩

end GraphCounts
