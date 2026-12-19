import GraphCounts.StackCompose

/-! Unary multiplication for polynomial query bounds. The inner pass
adds the second operand to the accumulator and restores it. -/
namespace GraphCounts.While.Counter
open Multi Binary Call

abbrev Slot := Bool ⊕ Bool
abbrev Prog := Code Slot Bool

def state (x y t z : ℕ) : Stacks Slot Bool
  | .inl false => unary x
  | .inl true => unary y
  | .inr false => unary t
  | .inr true => unary z

def tick : Act Slot Bool := fun _ i => match i with
  | .inl false => .idle
  | .inl true => .pop
  | .inr _ => .push true

def accumulate : Prog := .loop (fun w => (w (.inl true)).isSome) (.act tick)

theorem accumulate_exec (x y t z : ℕ) :
    Exec accumulate (state x y t z) (state x 0 (t+y) (z+y)) (2*y+1) := by
  induction y generalizing t z with
  | zero => exact Exec.stop (by rfl)
  | succ y ih =>
    have h : Exec (.act tick) (state x (y+1) t z) (state x y (t+1) (z+1)) 1 := by
      convert Exec.act tick (state x (y+1) t z) using 1
      funext i; rcases i with (i|i) <;> cases i <;> rfl
    rw [show t+(y+1) = t+1+y by omega,show z+(y+1) = z+1+y by omega,
      show 2*(y+1)+1 = 1+1+(2*y+1) by omega]
    exact Exec.more (by rfl) h (ih (t+1) (z+1))

def restore : Prog :=
  (Move.pair (Sum.inr false : Slot) (.inl true) (by decide)).lift (Move.move false)

theorem restore_exec (x y z : ℕ) :
    Exec restore (state x 0 y z) (state x y 0 z) (2*y+1) := by
  have h := Move.reverse_exec (unary y) []
  simp only [unary,List.reverse_replicate,List.append_nil,List.length_replicate] at h
  unfold restore
  refine Wiring.call _ h ?_ ?_
  · funext i; cases i <;> rfl
  · funext i; rcases i with (i|i) <;> cases i <;> rfl

def next : Act Slot Bool := fun _ i => match i with
  | .inl false => .pop
  | _ => .idle

def multiply : Prog := .loop (fun w => (w (.inl false)).isSome)
  (.seq (.act next) (.seq accumulate restore))

theorem multiply_exec (x y z : ℕ) :
    Exec multiply (state x y 0 z) (state 0 y 0 (z+x*y)) (x*(4*y+6)+1) := by
  induction x generalizing z with
  | zero =>
    rw [zero_mul,zero_mul,add_zero]
    exact Exec.stop (by rfl)
  | succ x ih =>
    have h : Exec (.act next) (state (x+1) y 0 z) (state x y 0 z) 1 := by
      convert Exec.act next (state (x+1) y 0 z) using 1
      funext i; rcases i with (i|i) <;> cases i <;> rfl
    have a := accumulate_exec x y 0 z
    rw [zero_add] at a
    rw [Nat.succ_mul,Nat.succ_mul,show z+(x*y+y) = z+y+x*y by omega,
      show x*(4*y+6)+(4*y+6)+1 =
        1+(1+1+(1+(2*y+1)+(2*y+1)))+(x*(4*y+6)+1) by omega]
    exact Exec.more (by rfl) (Exec.seq h (Exec.seq a (restore_exec x y (z+y)))) (ih (z+y))

end GraphCounts.While.Counter
