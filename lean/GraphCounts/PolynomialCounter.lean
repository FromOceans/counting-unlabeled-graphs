import GraphCounts.UnaryProduct

/-! Evaluate every natural polynomial expression as a unary word.
This includes the graph query count in a finite decoder. -/
namespace GraphCounts.While
open Multi Binary Call Mark.Joint

def writeConst : Word → Code Unit Bool
  | [] => last
  | a::x => .seq (writeConst x) (.act (fun _ _ => .push a))

theorem writeConst_exec (x : Word) :
    Exec (writeConst x) (fun _ => []) (fun _ => x) (2*x.length+1) := by
  induction x with
  | nil => exact Exec.act (fun _ => idle) _
  | cons a x ih =>
    rw [List.length_cons,show 2*(x.length+1)+1 = 1+(2*x.length+1)+1 by omega]
    exact Exec.seq ih (Exec.act (fun _ _ => .push a) _)

theorem StackPoly.constant (x : Word) : StackPoly (fun _ => x) := by
  refine ⟨Unit,inferInstance,writeConst x,fun _ => none,(),_,.const (2*x.length+1),fun n => ?_⟩
  exact ⟨_,_,writeConst_exec x,le_rfl,rfl⟩

theorem StackPoly.unary_add {f g : ℕ → ℕ} (hf : NatPolynomial f)
    (a : StackPoly (fun n => unary (f n))) (b : StackPoly (fun n => unary (g n))) :
    StackPoly (fun n => unary (f n+g n)) := by
  let w := Move.pair (Sum.inl false : Bool ⊕ Unit) (.inl true) (by decide)
  apply StackPoly.combine a b (w.lift (Move.move false)) (.inl true)
    (((NatPolynomial.const 2).mul hf).add (.const 1))
  intro n
  have h := Move.reverse_exec (unary (f n)) (unary (g n))
  simp only [unary,List.reverse_replicate,List.length_replicate,← List.replicate_add] at h
  refine ⟨Space.inputs Unit [] (unary (f n+g n)),(w.call h ?_ ?_).within,rfl⟩
  · funext i; cases i <;> rfl
  · funext i; rcases i with (i|i)
    · cases i <;> rfl
    · rfl

theorem StackPoly.unary_mul {f g : ℕ → ℕ} (hf : NatPolynomial f) (hg : NatPolynomial g)
    (a : StackPoly (fun n => unary (f n))) (b : StackPoly (fun n => unary (g n))) :
    StackPoly (fun n => unary (f n*g n)) := by
  apply StackPoly.combine a b Counter.multiply (.inr true)
    ((hf.mul (((NatPolynomial.const 4).mul hg).add (.const 6))).add (.const 1))
  intro n
  have e : Space.inputs Bool (unary (f n)) (unary (g n)) = Counter.state (f n) (g n) 0 0 := by
    funext i; rcases i with (i|i) <;> cases i <;> rfl
  have h := Counter.multiply_exec (f n) (g n) 0
  rw [zero_add] at h
  rw [e]
  exact ⟨_,h.within,rfl⟩

theorem StackPoly.counter {f : ℕ → ℕ} (hf : NatPolynomial f) :
    StackPoly (fun n => unary (f n)) := by
  induction hf with
  | const n => exact StackPoly.constant _
  | var => exact StackPoly.unary_input
  | add hf _ a b => exact StackPoly.unary_add hf a b
  | mul hf hg a b => exact StackPoly.unary_mul hf hg a b

theorem StackPoly.comp {f : ℕ → Word} {g : ℕ → ℕ}
    (h : StackPoly f) (b : NatPolynomial g) : StackPoly (fun n => f (g n)) :=
  h.substitute (StackPoly.counter b) b

end GraphCounts.While
