import GraphCounts.WhileMachine

/-! Preserve the complete output store of a finite-stack computation.
This strengthens the control-state simulation for function evaluation. -/
namespace GraphCounts.Multi
open Tableau.Tape GridClause.Layout.Joint.Source.Certificate
variable {I A Q : Type} (M : Machine I A Q) (raw : ℕ → Track)

theorem simulate_store (b : ℕ) (x : State I A Q) (t : ℕ) (h : Fits x.data b) :
    ∃ d ≤ b+t, (tick M)^[budget b t] (home raw b x) =
      home raw d ((advance M)^[t] x) := by
  induction t generalizing b x with
  | zero => exact ⟨b,le_rfl,by simp [budget]⟩
  | succ t ih =>
    cases e : M.done x.control with
    | false =>
      have a : Fits (advance M x).data (b+1) := by
        simp only [advance,e,Bool.false_eq_true,if_false]
        exact update_fits h _
      obtain ⟨d,hd,g⟩ := ih _ _ a
      refine ⟨d,by omega,?_⟩
      rw [budget_succ,Function.iterate_add_apply,one_step _ _ _ _ h e,g,
        Function.iterate_succ_apply]
    | true =>
      have a : advance M x = x := by simp [advance,e]
      refine ⟨b,Nat.le_add_right _ _,?_⟩
      rw [Function.iterate_fixed (frozen M raw b x e),Function.iterate_fixed a]

theorem run_store (b : ℕ) (x : State I A Q) (t : ℕ) (h : Fits x.data b) :
    let y := infiniteRun (rule M) (.ready x.control) (track raw b x.data) (budget b t)
    let z := (advance M)^[t] x
    y.head = 0 ∧ y.state = Mode.ready z.control ∧
      ∀ i j, (y.tape i).col j = (z.data j)[i]? := by
  obtain ⟨d,_,g⟩ := simulate_store M raw b x t h
  dsimp only
  rw [infiniteRun,run_eq]
  unfold home tick at g
  rw [g]
  exact ⟨rfl,rfl,fun _ _ => rfl⟩

end GraphCounts.Multi
