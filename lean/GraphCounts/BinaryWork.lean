import GraphCounts.BinaryDiv

/-! Word traversal bounds for all five arithmetic primitives. The counters
measure list cases, treating bounded Boolean logic and list constructors as
constant work. They are not execution times of the annotation functions. -/
namespace GraphCounts.Binary
open Arithmetic

def longWork : Word → Word → ℕ
  | [],_ => 1
  | b::x,y => longWork x y + 1 + rippleWork (b::(long x y).2) y

theorem long_le (x y : Word) :
    longWork x y ≤ 1+x.length*(1+2*width x y) := by
  induction x with
  | nil => simp [longWork]
  | cons b x ih =>
    have u : width x y ≤ width (b::x) y := by simp [width]
    have h := ih.trans (Nat.add_le_add_left (Nat.mul_le_mul_left x.length
      (Nat.add_le_add_left (Nat.mul_le_mul_left 2 u) 1)) 1)
    have t : rippleWork (b::(long x y).2) y ≤ 2*width (b::x) y := by
      have := (long_len x y).2
      simp only [rippleWork,align_length,List.length_cons,width]
      omega
    rw [longWork,List.length_cons,Nat.succ_mul]
    omega

def divideWork (x y : Word) :=
  y.length+1 + if (trim y).isEmpty then 0 else longWork x y

theorem divide_le (x y : Word) : divideWork x y ≤ 5*(width x y)^2 := by
  have a : x.length+1 ≤ width x y := by unfold width; omega
  have b : y.length+1 ≤ width x y := by unfold width; omega
  have h := long_le x y
  unfold divideWork
  split <;> nlinarith [Nat.mul_le_mul_right (width x y) a]

def raw : Op → Word → Word → Word
  | .add,x,y => plus x y
  | .sub,x,y => minus x y
  | .mul,x,y => times x y
  | .div,x,y => (divide x y).1
  | .mod,x,y => (divide x y).2

def rawWork : Op → Word → Word → ℕ
  | .add,x,y => plusWork x y
  | .sub,x,y => rippleWork x y
  | .mul,x,y => timesWork x y
  | .div,x,y => divideWork x y
  | .mod,x,y => divideWork x y

theorem raw_val (op : Op) (x y : Word) :
    value (raw op x y) = op.eval (value x) (value y) := by
  cases op
  · exact plus_val x y
  · exact minus_val x y
  · exact times_val x y
  · exact (divide_val x y).1
  · exact (divide_val x y).2

theorem raw_len (op : Op) (x y : Word) : (raw op x y).length + 1 ≤ 2*width x y := by
  have := plus_len x y
  have := minus_len x y
  have := times_len x y
  have := divide_len x y
  cases op <;> simp only [raw,width] <;> omega

theorem raw_le (op : Op) (x y : Word) : rawWork op x y ≤ 8*(width x y)^2 := by
  have a : width x y ≤ (width x y)^2 := by nlinarith
  cases op with
  | add => exact (plus_le x y).trans (by omega)
  | sub => exact (ripple_le x y).trans (by omega)
  | mul => exact times_le x y
  | div => exact (divide_le x y).trans (by omega)
  | mod => exact (divide_le x y).trans (by omega)

def run (op : Op) (x y : Word) := trim (raw op x y)

def work (op : Op) (x y : Word) :=
  rawWork op x y + ((raw op x y).length+1)

theorem run_val (op : Op) (x y : Word) :
    run op x y = (op.eval (value x) (value y)).bits := by
  rw [run,trim_eq,raw_val]

theorem work_le (op : Op) (x y : Word) : work op x y ≤ 10*(width x y)^2 := by
  have a : width x y ≤ (width x y)^2 := by nlinarith
  have := raw_le op x y
  have := raw_len op x y
  unfold work
  omega

theorem event_out (e : Event) : run e.op e.x.bits e.y.bits = e.out.bits := by
  rw [run_val,of_nat,of_nat,Event.out]

def eventWork (e : Event) := work e.op e.x.bits e.y.bits

theorem event_le (e : Event) : eventWork e ≤ 10*e.cost := by
  have a := work_le e.op e.x.bits e.y.bits
  rw [width,Nat.size_eq_bits_len,Nat.size_eq_bits_len] at a
  exact a

theorem trace_le (l : List Event) : (l.map eventWork).sum ≤ 10*cost l := by
  induction l with
  | nil => simp [cost]
  | cons e l ih =>
    simp only [cost,List.map_cons,List.sum_cons,Nat.mul_add]
    exact Nat.add_le_add (event_le e) ih

end GraphCounts.Binary
