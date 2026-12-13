import GraphCounts.BinaryMul

/-! Long division from the most significant end of the input.
A single ripple subtraction supplies both the quotient bit and the
candidate remainder. Division by zero follows the natural-number conventions. -/
namespace GraphCounts.Binary

def long : Word → Word → Word × Word
  | [],_ => ([],[])
  | b::xs,y =>
    let t := long xs y
    let r := b :: t.2
    let d := diff r y
    if d.2 then (false::t.1,r) else (true::t.1,d.1)

theorem long_inv (x y : Word) (hy : 0 < value y) :
    value (long x y).2 + value y * value (long x y).1 = value x ∧
      value (long x y).2 < value y := by
  induction x with
  | nil => simp [long,value,hy]
  | cons b x ih =>
    have bit := digit_le b
    have lo : value (b::(long x y).2) < 2*value y := by rw [value]; omega
    have eq : value (b::(long x y).2) + value y * (2*value (long x y).1) =
        value (b::x) := by
      rw [value,value,← ih.1]
      ring
    simp only [long]
    split
    · next h =>
      refine ⟨?_,(borrow _ _).mp h⟩
      rw [show value (false::(long x y).1) = 2*value (long x y).1 by simp [value,digit]]
      exact eq
    · next h =>
      have a : value y ≤ value (b::(long x y).2) := le_of_not_gt (fun u => h ((borrow _ _).mpr u))
      rw [diff_val (by simpa using h),show value (true::(long x y).1) =
        1+2*value (long x y).1 by rfl,
        Nat.mul_add, Nat.mul_one]
      omega

theorem long_len (x y : Word) :
    (long x y).1.length = x.length ∧ (long x y).2.length ≤ x.length+y.length := by
  induction x with
  | nil => simp [long]
  | cons b x ih =>
    simp only [long]
    split <;> simp only [List.length_cons,diff_len] <;> omega

def divide (x y : Word) : Word × Word :=
  if (trim y).isEmpty then ([],x) else long x y

theorem divide_val (x y : Word) :
    value (divide x y).1 = value x / value y ∧ value (divide x y).2 = value x % value y := by
  by_cases e : value y = 0
  · simp [divide,trim_eq,e,value]
  · have h : ¬ (trim y).isEmpty = true := by
      intro he
      apply e
      rw [← trim_value y,List.isEmpty_iff.mp he,value]
    rw [divide,if_neg h]
    have p := Nat.pos_of_ne_zero e
    obtain ⟨a,b⟩ := (Nat.div_mod_unique p).mpr (long_inv x y p)
    exact ⟨a.symm,b.symm⟩

theorem divide_len (x y : Word) :
    (divide x y).1.length ≤ x.length ∧ (divide x y).2.length ≤ x.length+y.length := by
  unfold divide
  split
  · exact ⟨Nat.zero_le _,Nat.le_add_right _ _⟩
  · exact ⟨(long_len _ _).1.le,(long_len _ _).2⟩

end GraphCounts.Binary
