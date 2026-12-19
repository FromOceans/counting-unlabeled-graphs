import GraphCounts.HeadOutput
import GraphCounts.StackCompose

/-! Equivalence for unary-to-binary functions, with the output word
specified on every cell and a polynomial bound for both simulations. -/
namespace GraphCounts
open While Multi Binary Tableau.Tape Mark.Joint

namespace While.Head
variable {A Q : Type} (M : Transducer A Q)

noncomputable def program : Code (Port A Q) Bool :=
  .seq (.act (init M)) (.seq (simulate M) (extract M))

theorem reverse_exec (n t : ℕ) (x : Word)
    (h : let y := infiniteRun M.rule M.start (fun i => M.symbol (decide (i < n))) t
         y.head = 0 ∧ M.halt y.state ∧ ∀ i, M.output (y.tape i) = x[i]?) :
    ∃ s k, Exec (program M) (unaryData (source M) n) s k ∧
      k ≤ 2*n+6*t+11 ∧ s .out = x.reverse := by
  dsimp only at h
  rw [infiniteRun,run_eq,← initial_eq M n] at h
  obtain ⟨z,⟨k,u,hk⟩,e⟩ := simulate_exec M (initial M n) t h.2.1
  rw [← e] at h
  have a := init_exec M n
  have b := extract_exec M z x h.1 h.2.2
  have d := u.fits (a.fits (unary_fits _ _)) (.r (blank M))
  simp only [bank,line,List.length_map] at d
  exact ⟨_,_,Exec.seq a (Exec.seq u b),by omega,rfl⟩

end While.Head

theorem TapePoly.stack {f : ℕ → Word} (h : TapePoly f) : StackPoly f := by
  classical
  obtain ⟨T,hT,A,Q,_,_,M,u⟩ := h
  have b : StackPoly (fun n => (f n).reverse) := by
    refine ⟨_,inferInstance,Head.program M,Head.source M,.out,_,
      (((NatPolynomial.const 2).mul .var).add ((NatPolynomial.const 6).mul hT)).add (.const 11),
      fun n => ?_⟩
    exact Head.reverse_exec M n (T n) (f n) (u n)
  simpa only [List.reverse_reverse] using b.reverse

theorem tape_iff_stack (f : ℕ → Word) : TapePoly f ↔ StackPoly f :=
  ⟨TapePoly.stack,StackPoly.tape⟩

end GraphCounts
