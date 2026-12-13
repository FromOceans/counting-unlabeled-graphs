import GraphCounts.SweepRule

/-! In the outgoing sweep, the processed prefix contains the result of
pushes. The unread suffix is exactly the old tape. -/
namespace GraphCounts.Multi
open Tableau.Tape GridClause.Layout.Joint.Source.Certificate
variable {I A Q : Type} (M : Machine I A Q) (raw : ℕ → Track)
variable (b : ℕ) (s : Stacks I A) (u : Command I A) (q : Q)

def midway (i : ℕ) : Symbol I A :=
  ⟨raw i,true,decide (i = 0),middle u s i⟩

def outgoing (j : ℕ) : TapeState I A Q :=
  ⟨fun i => if i < j then midway raw s u i else track raw b s i,
   j,.down q u (decide (j = 0)) (column s (j-1))⟩

def returning (j : ℕ) : TapeState I A Q :=
  ⟨fun i => if i ≤ j then midway raw s u i else track raw (b+1) (update u s) i,
   j,.up q u (middle u s (j+1))⟩

theorem tick_to {x y : TapeState I A Q}
    (w : write x.state (x.tape x.head) = y.tape x.head)
    (t : ∀ i, i ≠ x.head → x.tape i = y.tape i)
    (d : shift (move x.state (x.tape x.head)) x.head = y.head)
    (e : changeMode M x.state (x.tape x.head) = y.state) :
    tick M x = y := by
  have a : (tick M x).tape = y.tape := by
    funext i
    simp only [tick,Tableau.Tape.step,rule]
    split
    · subst i; exact w
    · exact t i (by assumption)
  have f : (tick M x).head = y.head := d
  have g : (tick M x).state = y.state := e
  exact (show ∀ x y : TapeState I A Q, x.tape = y.tape → x.head = y.head →
    x.state = y.state → x = y by rintro ⟨_,_,_⟩ ⟨_,_,_⟩; simp; tauto) _ _ a f g

theorem start_out (x : State I A Q) (h : M.done x.control = false) :
    tick M (home raw b x) =
      outgoing raw b x.data (M.cmd x.control (column x.data 0))
        (M.next x.control (column x.data 0)) 0 := by
  apply tick_to
  · rfl
  · intro i _
    simp [outgoing,home]
  · rfl
  · simp [home,outgoing,changeMode,h,track]

theorem out_step {j : ℕ} (hj : j < b) :
    tick M (outgoing raw b s u q j) = outgoing raw b s u q (j+1) := by
  apply tick_to
  · simp [outgoing,write,midway,middle,track]
  · intro i h
    change i ≠ j at h
    have e : i < j+1 ↔ i < j := by omega
    simp only [outgoing,e]
  · simp [outgoing,track,move,hj,shift]
  · simp [outgoing,track,changeMode,hj]

theorem out_run (j : ℕ) (hj : j ≤ b) :
    (tick M)^[j] (outgoing raw b s u q 0) = outgoing raw b s u q j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply',ih (by omega),out_step _ _ _ _ _ _ hj]

end GraphCounts.Multi
