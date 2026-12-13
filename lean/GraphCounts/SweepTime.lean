import GraphCounts.SweepBack

/-! Simulate a bounded number of simultaneous stack transitions. The
single-tape rule and alphabet are fixed independently of the time bound. -/
namespace GraphCounts.Multi
open Tableau.Tape GridClause.Layout.Joint.Source.Certificate
variable {I A Q : Type} (M : Machine I A Q) (raw : ℕ → Track)
variable (b : ℕ) (x : State I A Q)

theorem one_step (h : Fits x.data b) (e : M.done x.control = false) :
    (tick M)^[2*b+3] (home raw b x) = home raw (b+1) (advance M x) := by
  rw [show 2*b+3 = (b+1)+(1+(b+1)) by omega,Function.iterate_add_apply,
    Function.iterate_add_apply _ 1 (b+1),Function.iterate_succ_apply _ b (home raw b x),start_out _ _ _ _ e,
    out_run _ _ _ _ _ _ _ le_rfl,Function.iterate_one,turn _ _ _ _ _ _ h,
    back_run _ _ _ _ _ _ _ le_rfl]
  simp only [advance,e,Bool.false_eq_true,if_false]

theorem frozen (h : M.done x.control = true) : tick M (home raw b x) = home raw b x := by
  apply tick_to
  · rfl
  · intro _ _; rfl
  · rfl
  · simp [home,changeMode,h]

def budget (b t : ℕ) := t*(2*b+t+2)

theorem budget_succ (t : ℕ) : budget b (t+1) = budget (b+1) t + (2*b+3) := by
  unfold budget
  ring

theorem simulate (t : ℕ) (h : Fits x.data b) :
    ((tick M)^[budget b t] (home raw b x)).state =
      Mode.ready (((advance M)^[t] x).control) := by
  induction t generalizing b x with
  | zero => simp [budget,home]
  | succ t ih =>
    cases e : M.done x.control with
    | false =>
      have a : Fits (advance M x).data (b+1) := by
        simp only [advance,e,Bool.false_eq_true,if_false]
        exact update_fits h _
      rw [budget_succ,Function.iterate_add_apply,one_step _ _ _ _ h e,
        ih _ _ a,Function.iterate_succ_apply]
    | true =>
      have a : advance M x = x := by simp [advance,e]
      rw [Function.iterate_fixed (frozen M raw b x e),Function.iterate_fixed a]
      rfl

theorem run_eq {S : Type} (f : S → S) (x : S) (t : ℕ) :
    Tableau.run f x t = f^[t] x := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Tableau.run,ih,Function.iterate_succ_apply']

end GraphCounts.Multi
