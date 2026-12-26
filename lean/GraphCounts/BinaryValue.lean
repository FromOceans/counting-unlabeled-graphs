import GraphCounts.ExponentialCollapse

/-! Read arbitrary binary numerals, including noncanonical inputs.
For the return direction use canonical binary expansions, so the
exponential clock is bounded linearly in the unary input length. -/
namespace GraphCounts.Padding
open While While.Params Binary Mark.Joint

theorem code_eq (x : Word) : code x = value x + scale x := by
  unfold code scale
  induction x with
  | nil => rfl
  | cons a x ih =>
    rw [List.cons_append,value,ih,value,List.length_cons,pow_succ]
    omega

theorem scale_small : input.Small scale :=
  (show input.Easy id from argument input ()).width.twicePow ⟨_,.var,fun _ => le_rfl⟩

theorem value_small : input.Small value := by
  simpa only [code_eq,Nat.add_sub_cancel] using code_small.sub scale_small

theorem scale_bits (n : ℕ) : scale n.bits ≤ 2*n+1 := by
  rw [scale,Nat.size_eq_bits_len]
  by_cases e : n = 0
  · simp [e]
  · have h := Nat.size_pos.mpr (Nat.pos_of_ne_zero e)
    have p := Nat.lt_size.mp (show n.size-1 < n.size by omega)
    conv => lhs; rw [← Nat.sub_add_cancel h,pow_succ]
    exact (Nat.mul_le_mul_right 2 p).trans (by omega)

theorem bits_input : Preserves input root Nat.bits := by
  have b : root.Easy Nat.bits := (show root.Small id from root_poly .var).large
  intro f hf
  exact two_inputs (D := input) (u := Nat.bits) b b (fun _ => false) (fun _ _ => rfl)
    ⟨_,((NatPolynomial.const 2).mul .var).add (.const 1),scale_bits⟩ hf

theorem binary_iff (f : ℕ → ℕ) :
    FE (fun x => f (value x)) ↔ TapePoly (fun n => (f n).bits) := by
  constructor
  · intro h
    have u : root.Large (fun n => f (value n.bits)) := bits_input.large h
    simp only [of_nat] at u
    exact (to_stack u).tape
  · intro h
    exact value_small.apply_word h.stack

theorem first_input {q : ℕ → ℕ} (h : NatPolynomial q) :
    Preserves input (binaryCert h) Sigma.fst := by
  have b : (binaryCert h).Easy Sigma.fst := argument (binaryCert h) false
  intro f hf
  exact two_inputs (D := input) (u := Sigma.fst) b b (fun _ => false) (fun _ _ => rfl) ⟨_,.var,fun _ => le_rfl⟩ hf

end GraphCounts.Padding
