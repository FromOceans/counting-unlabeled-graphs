import GraphCounts.FamilyCall

/-! Initialize a subroutine from a reversed word and a descending
counter. Copies of the word are retained during counter preparation. -/
namespace GraphCounts.While.Carry
open Multi Binary Call Batch
variable {I : Type}

def copies (mask : I → Bool) (w : Word) : Data I := fun i => if mask i then w else []

def scatter (mask : I → Bool) : Act (Port I) Bool := fun v i => match i with
  | .inl false => .idle
  | .inl true => .pop
  | .inr j => if mask j then Row.save (v (.inl true)) else .idle

def spread (mask : I → Bool) : Call.Prog I :=
  .loop (fun v => (v (.inl true)).isSome) (.act (scatter mask))

theorem scatter_exec (mask : I → Bool) (x y w : Word) (a : Bool) :
    Exec (.act (scatter mask)) (frame x (a::y) (copies mask w))
      (frame x y (copies mask (a::w))) 1 := by
  convert Exec.act (scatter mask) (frame x (a::y) (copies mask w)) using 1
  funext i
  rcases i with (b|i)
  · cases b <;> rfl
  · simp only [update,scatter,frame,copies]
    split <;> rfl

theorem spread_aux (mask : I → Bool) (x y w : Word) :
    Exec (spread mask) (frame x y (copies mask w))
      (frame x [] (copies mask (y.reverse ++ w))) (2*y.length+1) := by
  induction y generalizing w with
  | nil => exact Exec.stop rfl
  | cons a y ih =>
    rw [List.reverse_cons,List.append_assoc,List.length_cons,
      show 2*(y.length+1)+1 = 1+1+(2*y.length+1) by omega]
    exact Exec.more rfl (scatter_exec _ _ _ _ _) (ih (a::w))

theorem spread_exec (mask : I → Bool) (x w : Word) :
    Exec (spread mask) (frame x w.reverse (blank I))
      (frame x [] (copies mask w)) (2*w.length+1) := by
  have h := spread_aux mask x w.reverse []
  rw [List.reverse_reverse,List.append_nil,List.length_reverse,
    show copies mask [] = blank I by funext i; simp [copies,blank]] at h
  exact h

def work (src : I → Option Bool) (n : ℕ) (s : Data I) := merge (unaryData src n) s

theorem fan_keep (src : I → Option Bool) (n m : ℕ) (s : Data I) :
    Exec (.act (fan src)) (frame (unary (n+1)) (unary m) (work src m s))
      (frame (unary n) (unary (m+1)) (work src (m+1) s)) 1 := by
  convert Exec.act (fan src) (frame (unary (n+1)) (unary m) (work src m s)) using 1
  funext i
  rcases i with (b|i)
  · cases b <;> rfl
  · simp only [update,fan,frame,work,merge,unaryData]
    cases src i <;> rfl

theorem copy_keep (src : I → Option Bool) (n m : ℕ) (s : Data I) :
    Exec (copying src) (frame (unary n) (unary m) (work src m s))
      (frame [] (unary (m+n)) (work src (m+n) s)) (2*n+1) := by
  induction n generalizing m with
  | zero => exact Exec.stop rfl
  | succ n ih =>
    rw [show m+(n+1) = m+1+n by omega,show 2*(n+1)+1 = 1+1+(2*n+1) by omega]
    exact Exec.more rfl (fan_keep _ _ _ _) (ih (m+1))

theorem setup_keep (src : I → Option Bool) (n : ℕ) (s : Data I) :
    Exec (setup src) (frame (unary n) [] s)
      (frame (unary n) [] (work src n s)) (4*n+3) := by
  have h := copy_keep src n 0 s
  rw [zero_add,show work src 0 s = s by
    funext i; simp only [work,merge,unaryData]; cases src i <;> rfl] at h
  rw [show 4*n+3 = 1+(2*n+1)+(2*n+1) by omega]
  exact Exec.seq h (restore_exec _ _)

end GraphCounts.While.Carry
