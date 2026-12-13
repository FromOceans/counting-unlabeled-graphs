import GraphCounts.ScanProfile

/-! Little-endian words. Intermediate results may have leading zeros.
Canonicalization is one traversal, with a constant-size test on return. -/
namespace GraphCounts.Binary

abbrev Word := List Bool

def digit (b : Bool) : ℕ := if b then 1 else 0

def value : Word → ℕ
  | [] => 0
  | b::bs => digit b + 2*value bs

theorem digit_le (b : Bool) : digit b ≤ 1 := by cases b <;> decide

theorem value_lt (x : Word) : value x < 2^x.length := by
  induction x with
  | nil => decide
  | cons b x ih =>
    rw [value,List.length_cons,pow_succ]
    have := digit_le b
    omega

theorem of_nat (n : ℕ) : value n.bits = n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases e : n = 0
    · subst n; simp [value]
    have a := ih (n/2) (by omega)
    by_cases d : n%2 = 0
    · have p := Nat.bit0_bits (n/2) (by omega)
      rw [show 2*(n/2) = n by omega] at p
      rw [p,value,a]
      simp [digit]
      omega
    · have p := Nat.bit1_bits (n/2)
      rw [show 2*(n/2)+1 = n by omega] at p
      rw [p,value,a]
      simp [digit]
      omega

def trim : Word → Word
  | [] => []
  | b::bs =>
    let t := trim bs
    if b || !t.isEmpty then b::t else []

theorem trim_eq (x : Word) : trim x = (value x).bits := by
  induction x with
  | nil => simp [trim,value]
  | cons b x ih =>
    rw [trim,ih,value]
    cases b with
    | false =>
      by_cases e : value x = 0
      · simp [digit,e]
      · have h : (value x).bits ≠ [] := by
          intro a
          apply e
          simpa [a,value] using (of_nat (value x)).symm
        simp [digit,Nat.bit0_bits _ e,h]
    | true => simp [digit,add_comm 1,Nat.bit1_bits]

theorem trim_value (x : Word) : value (trim x) = value x := by rw [trim_eq,of_nat]

theorem trim_length (x : Word) : (trim x).length = (value x).size := by
  rw [trim_eq,Nat.size_eq_bits_len]

theorem trim_le (x : Word) : (trim x).length ≤ x.length := by
  rw [trim_length]
  exact Nat.size_le.mpr (value_lt x)

end GraphCounts.Binary
