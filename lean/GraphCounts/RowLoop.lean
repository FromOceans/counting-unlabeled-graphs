import GraphCounts.RowBody

/-! Fold over the reversed input. The exact running time is a sum of
variable row lengths, bounded here by a quadratic in the input width. -/
namespace GraphCounts.While.Row
open Multi Binary

def loop (d : Bool) : Prog :=
  .loop (fun w => (w .input).isSome) (body d)

def ticks (d : Bool) : Word → Word → ℕ
  | [],_ => 0
  | b::x,y => ticks d x y + (1+latency d b x y)

theorem loop_aux (d : Bool) (x y rest : Word) {s : Store} {n : ℕ}
    (e : Exec (loop d) (checkpoint d x y rest) s n) :
    Exec (loop d) (ready (x.reverse ++ rest) y [] []) s (ticks d x y+n) := by
  induction x generalizing rest n with
  | nil =>
    rw [ticks,zero_add]
    cases d <;> exact e
  | cons b x ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,ticks,add_assoc]
    apply ih (b::rest)
    exact Exec.more (by rfl) (body_exec d b x y rest) e

theorem loop_exec (d : Bool) (x y : Word) :
    Exec (loop d) (ready x.reverse y [] []) (checkpoint d x y []) (ticks d x y+1) := by
  simpa only [List.append_nil] using
    loop_aux d x y [] (s := checkpoint d x y []) (n := 1) (Exec.stop (by rfl))

theorem result_len (d : Bool) (x y : Word) :
    (result d x y).1.length ≤ x.length ∧ (result d x y).2.length ≤ 2*x.length+y.length := by
  have := long_len x y
  have := times_len x y
  cases d <;> simp only [result,if_true,Bool.false_eq_true,if_false,List.length_nil] <;> omega

theorem latency_le (d b : Bool) (x y : Word) :
    1+latency d b x y ≤ 8*width (b::x) y := by
  have := (result_len d x y).2
  simp only [latency,width,List.length_cons]
  split_ifs <;> omega

theorem ticks_le (d : Bool) (x y : Word) :
    ticks d x y ≤ x.length*(8*width x y) := by
  induction x with
  | nil => simp [ticks]
  | cons b x ih =>
    rw [ticks,List.length_cons,Nat.succ_mul]
    exact Nat.add_le_add (ih.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      (by simp [width])))) (latency_le d b x y)

theorem loop_le (d : Bool) (x y : Word) :
    ticks d x y+1 ≤ 8*(width x y)^2 := by
  have h : x.length+1 ≤ width x y := by unfold width; omega
  nlinarith [ticks_le d x y,Nat.mul_le_mul_right (width x y) h]

end GraphCounts.While.Row
