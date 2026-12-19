import GraphCounts.RowWide

/-! Common interface to the five binary gates. All nine stacks except
the output are empty on return. The bound applies to actual dispatches. -/
namespace GraphCounts.While.Row
open Multi Binary Arithmetic

def small : Wiring Arith.Port Slot where
  pick
    | .x => .r
    | .y => .y
    | .tmp => .tmp
    | .carry => .c
    | .out => .out
  route
    | .r => some .x
    | .y => some .y
    | .tmp => some .tmp
    | .c => some .carry
    | .out => some .out
    | _ => none
  left i := by cases i <;> rfl
  right j i e := by cases j <;> cases i <;> first | rfl | contradiction

theorem small_exec {p : Arith.Program} {x y o : Word} {n : ℕ}
    (h : Exec p (Arith.data x y [] false []) (Arith.data [] [] [] false o) n) :
    Exec (small.lift p) (start x y) (output o) n := by
  refine small.call h ?_ ?_ <;> funext i <;> cases i <;> rfl

def gate : Op → Prog
  | .add => small.lift Arith.add
  | .sub => small.lift Arith.sub
  | .mul => wide false false
  | .div => wide true true
  | .mod => wide true false

def time : Op → Word → Word → ℕ
  | .add,x,y => 4*max x.length y.length+7
  | .sub,x,y => 4*max x.length y.length+6
  | .mul,x,y => wideTime false false x y
  | .div,x,y => wideTime true true x y
  | .mod,x,y => wideTime true false x y

theorem gate_exec (op : Op) (x y : Word) :
    Exec (gate op) (start x y) (output (op.eval (value x) (value y)).bits) (time op x y) := by
  cases op
  · exact small_exec (Arith.add_exec x y)
  · exact small_exec (Arith.sub_exec x y)
  · exact wide_exec false false (by decide) x y
  · exact wide_exec true true (by decide) x y
  · exact wide_exec true false (by decide) x y

theorem time_le (op : Op) (x y : Word) : time op x y ≤ 12*(width x y)^2 := by
  have h : width x y ≤ (width x y)^2 := by nlinarith
  cases op
  · simp only [time,width] at *; omega
  · simp only [time,width] at *; omega
  · exact wideTime_le _ _ _ _
  · exact wideTime_le _ _ _ _
  · exact wideTime_le _ _ _ _

def duration (e : Event) := time e.op e.x.bits e.y.bits

theorem event_exec (e : Event) :
    Exec (gate e.op) (start e.x.bits e.y.bits) (output e.out.bits) (duration e) := by
  simpa only [of_nat] using gate_exec e.op e.x.bits e.y.bits

theorem duration_le (e : Event) : duration e ≤ 12*e.cost := by
  have h := time_le e.op e.x.bits e.y.bits
  rw [width,Nat.size_eq_bits_len,Nat.size_eq_bits_len] at h
  exact h

theorem durations_le (es : List Event) : (es.map duration).sum ≤ 12*cost es := by
  induction es with
  | nil => simp [cost]
  | cons e es ih =>
    simp only [cost,List.map_cons,List.sum_cons,Nat.mul_add]
    exact Nat.add_le_add (duration_le e) ih

end GraphCounts.While.Row
