import GraphCounts.SweepOut

/-! Turn at the first unused column, apply all pops on the way back and
erase the origin marker. The empty working region is allowed. -/
namespace GraphCounts.Multi
open Tableau.Tape GridClause.Layout.Joint.Source.Certificate
variable {I A Q : Type} (M : Machine I A Q) (raw : ℕ → Track)
variable (b : ℕ) (s : Stacks I A) (u : Command I A) (q : Q)

theorem turn (h : Fits s b) :
    tick M (outgoing raw b s u q b) = returning raw b s u q b := by
  apply tick_to
  · simp [outgoing,returning,write,midway,middle,track]
  · intro i hi
    change i ≠ b at hi
    by_cases e : i < b
    · simp [outgoing,returning,e,e.le]
    · have z : b < i := by omega
      simp only [outgoing,returning,if_neg e,if_neg (not_le.mpr z)]
      simp [track,empty_column h z.le,empty_column (update_fits h u) z,e,
        show ¬ i < b+1 by omega]
  · simp [outgoing,returning,move,shift,track]
  · simp [outgoing,returning,changeMode,track,middle_empty h (Nat.lt_succ_self _)]

theorem back_step (j : ℕ) (hj : j < b) :
    tick M (returning raw b s u q (j+1)) = returning raw b s u q j := by
  apply tick_to
  · simp [returning,write,midway,track,two_pass,hj]
  · intro i h
    change i ≠ j+1 at h
    have e : i ≤ j+1 ↔ i ≤ j := by omega
    simp only [returning,e]
  · simp [returning,midway,move,shift]
  · simp [returning,midway,changeMode]

theorem back_end :
    tick M (returning raw b s u q 0) = home raw (b+1) ⟨q,update u s⟩ := by
  apply tick_to
  · simp [returning,home,midway,write,two_pass,track]
  · intro i h
    change i ≠ 0 at h
    simp [returning,home,h]
  · simp [returning,home,midway,move,shift]
  · simp [returning,home,midway,changeMode]

theorem back_run (j : ℕ) (hj : j ≤ b) :
    (tick M)^[j+1] (returning raw b s u q j) = home raw (b+1) ⟨q,update u s⟩ := by
  induction j with
  | zero => exact back_end _ _ _ _ _ _
  | succ j ih =>
    rw [Function.iterate_succ_apply,back_step _ _ _ _ _ _ _ hj,ih (by omega)]

end GraphCounts.Multi
