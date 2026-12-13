import GraphCounts.Ripple

/-! Binary addition, comparison and truncated subtraction. -/
namespace GraphCounts.Binary

def plus (x y : Word) : Word :=
  let s := ripple false (align x y) false
  s.1 ++ [s.2]

def diff (x y : Word) := ripple true (align x y) false

def minus (x y : Word) : Word :=
  let d := diff x y
  if d.2 then [] else d.1

theorem append_bit (x : Word) (b : Bool) :
    value (x ++ [b]) = value x + 2^x.length * digit b := by
  induction x with
  | nil => simp [value]
  | cons a x ih =>
    simp only [List.cons_append,value,List.length_cons,ih,pow_succ',mul_assoc]
    omega

theorem plus_val (x y : Word) : value (plus x y) = value x + value y := by
  have h := ripple_add (align x y) false
  rw [(align_val x y).1,(align_val x y).2,show digit false = 0 from rfl,add_zero] at h
  simp only [plus,append_bit,ripple_length]
  exact h

theorem plus_len (x y : Word) : (plus x y).length = max x.length y.length + 1 := by
  simp [plus,ripple_length,align_length]

theorem diff_len (x y : Word) : (diff x y).1.length = max x.length y.length := by
  rw [diff,ripple_length,align_length]

theorem diff_eq (x y : Word) :
    value (diff x y).1 + value y =
      value x + 2^(max x.length y.length) * digit (diff x y).2 := by
  have h := ripple_sub (align x y) false
  rw [(align_val x y).1,(align_val x y).2,show digit false = 0 from rfl,add_zero,align_length] at h
  exact h

theorem borrow (x y : Word) : (diff x y).2 = true ↔ value x < value y := by
  have a := value_lt (diff x y).1
  rw [diff_len] at a
  have h := diff_eq x y
  cases e : (diff x y).2 <;> simp [e,digit] at h ⊢ <;> omega

theorem diff_val {x y : Word} (h : (diff x y).2 = false) :
    value (diff x y).1 = value x - value y := by
  have e := diff_eq x y
  simp [h,digit] at e
  omega

theorem minus_val (x y : Word) : value (minus x y) = value x - value y := by
  simp only [minus]
  split
  · next h => exact (Nat.sub_eq_zero_of_le ((borrow x y).mp h).le).symm
  · next h => exact diff_val (by simpa using h)

theorem minus_len (x y : Word) : (minus x y).length ≤ max x.length y.length := by
  simp only [minus]
  split
  · exact Nat.zero_le _
  · exact (diff_len x y).le

end GraphCounts.Binary
