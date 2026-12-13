import GraphCounts.BinaryAdd

/-! Shift and add. A traversal of a word of length n costs n+1
list cases. The counters are mathematical annotations. -/
namespace GraphCounts.Binary

def width (x y : Word) := 1+x.length+y.length

def rippleWork (x y : Word) := 2*((align x y).length+1)

def plusWork (x y : Word) :=
  rippleWork x y + (ripple false (align x y) false).1.length + 1

theorem ripple_le (x y : Word) : rippleWork x y ≤ 2*width x y := by
  rw [rippleWork,align_length,width]
  omega

theorem plus_le (x y : Word) : plusWork x y ≤ 3*width x y := by
  rw [plusWork,ripple_length,rippleWork,align_length,width]
  omega

def times : Word → Word → Word
  | [], _ => []
  | b::xs,y =>
    let t := false :: times xs y
    if b then plus y t else t

theorem times_val (x y : Word) : value (times x y) = value x * value y := by
  induction x with
  | nil => simp [times,value]
  | cons b x ih =>
    cases b <;> simp [times,plus_val,value,digit,ih] <;> ring

theorem times_len (x y : Word) : (times x y).length ≤ 2*x.length+y.length := by
  induction x with
  | nil => simp [times]
  | cons b x ih =>
    cases b <;> simp only [times,Bool.false_eq_true,if_false,if_true,List.length_cons,plus_len] <;>
      omega

def timesWork : Word → Word → ℕ
  | [],_ => 1
  | b::xs,y =>
    timesWork xs y + 1 + if b then plusWork y (false::times xs y) else 0

theorem times_linear (x y : Word) :
    timesWork x y ≤ 1+x.length*(1+6*width x y) := by
  induction x with
  | nil => simp [timesWork]
  | cons b x ih =>
    have u : width x y ≤ width (b::x) y := by simp [width]
    have h := ih.trans (Nat.add_le_add_left (Nat.mul_le_mul_left x.length
      (Nat.add_le_add_left (Nat.mul_le_mul_left 6 u) 1)) 1)
    have a : plusWork y (false::times x y) ≤ 6*width (b::x) y := by
      apply (plus_le _ _).trans
      have := times_len x y
      simp only [width,List.length_cons]
      omega
    rw [timesWork,List.length_cons,Nat.succ_mul]
    split <;> omega

theorem times_le (x y : Word) : timesWork x y ≤ 8*(width x y)^2 := by
  apply (times_linear x y).trans
  have h : x.length + 1 ≤ width x y := by unfold width; omega
  nlinarith [Nat.mul_le_mul_right (width x y) h]

end GraphCounts.Binary
