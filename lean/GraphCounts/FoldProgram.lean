import GraphCounts.InterpreterTime

/-! Compile a left fold to accumulator instructions. Every step reads
only the most recent register and one literal, so operand growth can be
bounded by the total size of the remaining literals and the accumulator. -/
namespace GraphCounts.While.Fold
open Stack Arithmetic Binary

def code (o : Op) : List ℕ → Program
  | [] => .stop (.back [])
  | x::xs => .push o (.back []) (.imm x.bits) (code o xs)

def chunk (o : Op) (x : ℕ) : Word :=
  (true::tag o) ++ ((Arg.back []).pack ++ (Arg.imm x.bits).pack)

theorem code_pack (o : Op) (l : List ℕ) :
    (code o l).pack = (l.map (chunk o)).flatten ++ (Program.stop (.back [])).pack := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [code,Program.pack,List.map_cons,List.flatten_cons,chunk,List.cons_append,
      List.append_assoc,ih]

theorem code_eval (o : Op) (l : List ℕ) (x : ℕ) (s : Store) :
    (code o l).eval (x.bits::s) = (l.foldl o.eval x).bits := by
  induction l generalizing x s with
  | nil => rfl
  | cons y ys ih =>
    simp only [code,Program.eval,Arg.read,fetch,run_val,of_nat,List.foldl_cons,ih]

theorem size_op (o : Op) (x y : ℕ) : (o.eval x y).size ≤ x.size+y.size := by
  apply Nat.size_le.mpr
  rw [pow_add]
  have a : x+1 ≤ 2^x.size := by
    simpa only [of_nat,Nat.size_eq_bits_len] using value_lt x.bits
  have b : y+1 ≤ 2^y.size := by
    simpa only [of_nat,Nat.size_eq_bits_len] using value_lt y.bits
  apply lt_of_lt_of_le _ (Nat.mul_le_mul a b)
  have c : o.eval x y ≤ x*y+x+y := by
    cases o <;> simp only [Op.eval]
    · omega
    · omega
    · omega
    · exact (Nat.div_le_self x y).trans (by omega)
    · exact (Nat.mod_le _ _).trans (by omega)
  nlinarith

theorem size_step (o : Op) (x y : ℕ) (ys : List ℕ) :
    (o.eval x y).size+(code o ys).space ≤ x.size+(code o (y::ys)).space := by
  have h := size_op o x y
  simp only [code,Program.space,Arg.space,Nat.size_eq_bits_len]
  omega

theorem step_le (o : Op) (x y : ℕ) (s : Store) (r : ℕ) (h : x.size+y.size ≤ r) :
    stepFee o (.back []) (.imm y.bits) (storeBits (x.bits::s)) ≤ 24*(r+1)^2 := by
  have a := work_le o x.bits y.bits
  have b := size_op o x y
  have c := Nat.pow_le_pow_left (show 1+x.size+y.size ≤ r+1 by omega) 2
  have d : r+1 ≤ (r+1)^2 := by nlinarith
  simp only [stepFee,load,seek,storeBits,parse_payload,Arg.space,run_val,of_nat,width,
    List.length_nil,Nat.size_eq_bits_len] at a ⊢
  omega

theorem serial_le (o : Op) (l : List ℕ) (x : ℕ) (s : Store) (r : ℕ)
    (h : x.size+(code o l).space ≤ r) :
    serialWork (code o l) (x.bits::s) ≤ (l.length+1)*(24*(r+1)^2) := by
  induction l generalizing x s with
  | nil =>
    simp only [code,serialWork,stopFee,load,seek,storeBits,parse_payload,Arg.space,
      Nat.size_eq_bits_len,List.length_nil,zero_add,one_mul]
    nlinarith
  | cons y ys ih =>
    have q := ih (o.eval x y) (x.bits::s) ((size_step o x y ys).trans h)
    have t : x.size+y.size ≤ r := by
      simp only [code,Program.space,Arg.space,Nat.size_eq_bits_len] at h
      omega
    simp only [code,serialWork,Arg.read,fetch,run_val,of_nat,List.length_cons]
    rw [Nat.succ_mul,add_comm _ (24*(r+1)^2)]
    exact Nat.add_le_add (step_le o x y s r t) q

end GraphCounts.While.Fold
