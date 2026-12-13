import GraphCounts.BinaryWords

/-! Single-bit full adder and subtractor sharing the same ripple loop.
A missing high bit is zero. The final flag is a carry or a borrow. -/
namespace GraphCounts.Binary

def align : Word → Word → List (Bool × Bool)
  | [], y => y.map (fun b => (false,b))
  | x, [] => x.map (fun a => (a,false))
  | a::x,b::y => (a,b)::align x y

theorem align_length (x y : Word) : (align x y).length = max x.length y.length := by
  induction x generalizing y with
  | nil => simp [align]
  | cons a x ih =>
    cases y with
    | nil => simp [align]
    | cons b y => simp only [align,List.length_cons,ih]; omega

theorem zeroes (n : ℕ) : value (List.replicate n false) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,value,digit,ih]

theorem align_val (x y : Word) :
    value ((align x y).map Prod.fst) = value x ∧
    value ((align x y).map Prod.snd) = value y := by
  induction x generalizing y with
  | nil => simp [align,zeroes,value]
  | cons a x ih =>
    cases y with
    | nil => simp [align,zeroes,value,digit,Function.comp_def]
    | cons b y => simp only [align,List.map_cons,value,(ih y).1,(ih y).2,and_self]

def rowBit (a b c : Bool) := xor (xor a b) c
def flag (sub a b c : Bool) :=
  let t := xor sub a
  (t && b) || (t && c) || (b && c)

theorem add_bit (a b c : Bool) :
    digit (rowBit a b c) + 2*digit (flag false a b c) = digit a + digit b + digit c := by
  cases a <;> cases b <;> cases c <;> decide

theorem sub_bit (a b c : Bool) :
    digit (rowBit a b c) + digit b + digit c = digit a + 2*digit (flag true a b c) := by
  cases a <;> cases b <;> cases c <;> decide

def ripple (sub : Bool) : List (Bool × Bool) → Bool → Word × Bool
  | [], c => ([],c)
  | (a,b)::xs,c =>
    let t := ripple sub xs (flag sub a b c)
    (rowBit a b c :: t.1,t.2)

theorem ripple_length (s : Bool) (xs : List (Bool × Bool)) (c : Bool) :
    (ripple s xs c).1.length = xs.length := by
  induction xs generalizing c with
  | nil => rfl
  | cons p xs ih => cases p; simp [ripple,ih]

theorem ripple_add (xs : List (Bool × Bool)) (c : Bool) :
    value (ripple false xs c).1 + 2^xs.length * digit (ripple false xs c).2 =
      value (xs.map Prod.fst) + value (xs.map Prod.snd) + digit c := by
  induction xs generalizing c with
  | nil => simp [ripple,value]
  | cons p xs ih =>
    obtain ⟨a,b⟩ := p
    have h := ih (flag false a b c)
    have e := add_bit a b c
    simp only [ripple,List.map_cons,value,List.length_cons,pow_succ',mul_assoc]
    omega

theorem ripple_sub (xs : List (Bool × Bool)) (c : Bool) :
    value (ripple true xs c).1 + value (xs.map Prod.snd) + digit c =
      value (xs.map Prod.fst) + 2^xs.length * digit (ripple true xs c).2 := by
  induction xs generalizing c with
  | nil => simp [ripple,value]
  | cons p xs ih =>
    obtain ⟨a,b⟩ := p
    have h := ih (flag true a b c)
    have e := sub_bit a b c
    simp only [ripple,List.map_cons,value,List.length_cons,pow_succ',mul_assoc]
    omega

end GraphCounts.Binary
