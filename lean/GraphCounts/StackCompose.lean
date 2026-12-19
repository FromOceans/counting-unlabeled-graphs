import GraphCounts.CallClear

/-! Substitution of a polynomially bounded unary argument, including
the cost of preparing fresh work stacks and collecting the result. -/
namespace GraphCounts.While
open Multi Binary Mark.Joint Call

theorem StackPoly.empty : StackPoly (fun _ => []) := by
  refine ⟨Unit,inferInstance,last,fun _ => none,(),_,.const 1,fun n => ?_⟩
  exact ⟨_,_,Exec.act _ _,le_rfl,rfl⟩

theorem StackPoly.unary_input : StackPoly unary := by
  refine ⟨Unit,inferInstance,last,fun _ => some true,(),_,.const 1,fun n => ?_⟩
  exact ⟨_,_,Exec.act _ _,le_rfl,rfl⟩

theorem StackPoly.reverse {f : ℕ → Word} (h : StackPoly f) :
    StackPoly (fun n => (f n).reverse) := by
  obtain ⟨r,hr,e⟩ := h.length
  let w := Move.pair (Sum.inl (α := Bool) (β := Unit) false) (.inl true) (by decide)
  apply StackPoly.combine h StackPoly.empty (w.lift (Move.move false)) (.inl true)
    (((NatPolynomial.const 2).mul hr).add (.const 1))
  intro n
  have a := Move.reverse_exec (f n) []
  rw [List.append_nil] at a
  have b : Exec (w.lift (Move.move false)) (Space.inputs Unit (f n) [])
      (Space.inputs Unit [] (f n).reverse) (2*(f n).length+1) := by
    refine w.call a ?_ ?_
    · funext i; cases i <;> rfl
    · funext i; rcases i with (i|i)
      · cases i <;> rfl
      · rfl
  exact ⟨_,b.within.weaken (Nat.add_le_add (Nat.mul_le_mul_left 2 (e n)) le_rfl),rfl⟩

theorem StackPoly.substitute {f : ℕ → Word} {g : ℕ → ℕ} (h : StackPoly f)
    (a : StackPoly (fun n => unary (g n))) (b : NatPolynomial g) :
    StackPoly (fun n => f (g n)) := by
  obtain ⟨I,_,p,src,o,T,hT,e⟩ := h
  have r : StackPoly (fun n => (f (g n)).reverse) := by
    apply StackPoly.combine a StackPoly.empty (invoke p src o) (.inl true)
      ((((NatPolynomial.const 6).mul b).add ((NatPolynomial.const 3).mul (hT.comp b))).add (.const 6))
    intro n
    have eq : Space.inputs I (unary (g n)) [] = frame (unary (g n)) [] (blank I) := by
      funext i; rcases i with (i|i)
      · cases i <;> rfl
      · rfl
    rw [eq]
    exact ⟨_,invoke_exec e (g n),rfl⟩
  simpa only [List.reverse_reverse] using r.reverse

end GraphCounts.While
