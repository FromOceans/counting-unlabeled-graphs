import GraphCounts.StackDepth
import GraphCounts.WhileMove

/-! Prepare a unary subroutine input and retain the caller's counter. -/
namespace GraphCounts.While.Call
open Multi Binary
variable {I : Type}

def fan (src : I → Option Bool) : Act (Port I) Bool := fun _ i => match i with
  | .inl false => .pop
  | .inl true => .push true
  | .inr j => match src j with
    | none => .idle
    | some a => .push a

def copying (src : I → Option Bool) : Prog I :=
  .loop (fun w => (w (.inl false)).isSome) (.act (fan src))

theorem unary_succ (n : ℕ) : unary (n+1) = true::unary n := List.replicate_succ

theorem fan_exec (src : I → Option Bool) (n m : ℕ) :
    Exec (.act (fan src)) (frame (unary (n+1)) (unary m) (unaryData src m))
      (frame (unary n) (unary (m+1)) (unaryData src (m+1))) 1 := by
  convert Exec.act (fan src) (frame (unary (n+1)) (unary m) (unaryData src m)) using 1
  funext i
  rcases i with (b|i)
  · cases b <;> rfl
  · simp only [update,fan,frame,unaryData]
    cases src i <;> rfl

theorem copying_exec (src : I → Option Bool) (n m : ℕ) :
    Exec (copying src) (frame (unary n) (unary m) (unaryData src m))
      (frame [] (unary (m+n)) (unaryData src (m+n))) (2*n+1) := by
  induction n generalizing m with
  | zero => exact Exec.stop (by rfl)
  | succ n ih =>
    rw [show m+(n+1) = m+1+n by omega,show 2*(n+1)+1 = 1+1+(2*n+1) by omega]
    exact Exec.more (by rfl) (fan_exec src n m) (ih (m+1))

def restore (I : Type) : Prog I :=
  (Space.left Bool I).lift
    ((Move.pair true false (by decide)).lift (Move.move false))

theorem restore_exec (n : ℕ) (s : Stacks I Bool) :
    Exec (restore I) (frame [] (unary n) s) (frame (unary n) [] s) (2*n+1) := by
  have h := Move.reverse_exec (unary n) []
  simp only [unary,List.reverse_replicate,List.append_nil,List.length_replicate] at h
  rw [frame_eq,frame_eq]
  apply Space.run_left
  refine Wiring.call _ h ?_ ?_ <;> funext i <;> cases i <;> rfl

def setup (src : I → Option Bool) : Prog I := .seq (copying src) (restore I)

theorem setup_exec (src : I → Option Bool) (n : ℕ) :
    Exec (setup src) (frame (unary n) [] (blank I))
      (frame (unary n) [] (unaryData src n)) (4*n+3) := by
  have h := copying_exec src n 0
  rw [zero_add] at h
  have e : unaryData src 0 = blank I := by
    funext i
    unfold unaryData
    cases src i <;> rfl
  rw [e] at h
  rw [show 4*n+3 = 1+(2*n+1)+(2*n+1) by omega]
  exact Exec.seq h (restore_exec _ _)

end GraphCounts.While.Call
