import GraphCounts.PrimeCube

/-! Uniform over all moduli, even when the modulus varies with n.
These lower bounds concern this traversal alone. -/
namespace GraphCounts.BitLayer.OnePass.Cut

theorem square_le_binary (r : ℕ) (u : 4 ≤ r) : r^2 ≤ 2^r := by
  induction r, u using Nat.le_induction with
  | base => decide
  | succ r h ih =>
    rw [pow_succ 2 r]
    nlinarith

theorem large_cube (C d n : ℕ) (b : 2^(3*(7*d+C+5)) ≤ n) :
    ∃ k, 4 ≤ k ∧ (k+1)^3 ≤ n ∧ C*(n+1)^d < 2^k := by
  let r := (n.size-1)/3
  have u := Nat.lt_size.mpr b
  have l : 7*d+C+5 ≤ r := by unfold r; omega
  have a : 3*r < n.size := by unfold r; omega
  have z : n.size ≤ 3*r+3 := by unfold r; omega
  have e := square_le_binary r (by omega)
  have y : 5 ≤ 2^r := by nlinarith
  refine ⟨2^r-1,by omega,?_,?_⟩
  · rw [Nat.sub_add_cancel (by omega),← pow_mul,Nat.mul_comm]
    exact Nat.lt_size.mp a
  · have g : C+(3*r+3)*d+1 < 2^r := by
      nlinarith [Nat.mul_le_mul_right r l]
    have s : n+1 ≤ 2^(3*r+3) := Nat.size_le.mp z
    apply lt_of_le_of_lt (Nat.mul_le_mul (Nat.lt_two_pow_self (n := C)).le
      (Nat.pow_le_pow_left s d))
    rw [← pow_mul,← pow_add]
    exact Nat.pow_lt_pow_right (by decide) (by omega)

theorem exceeds_polynomial (C d n m : ℕ) (b : 2^(3*(7*d+C+5)) ≤ n) :
    C*(n+1)^d < (evaluate n m).2.size ∧ C*(n+1)^d < calls n m := by
  obtain ⟨k,h,w,v⟩ := large_cube C d n b
  obtain ⟨s,t⟩ := cube_bound n m k h w
  exact ⟨v.trans_le s,v.trans t⟩

theorem no_polynomial_calls (modulus : ℕ → ℕ) :
    ¬ ∃ C d N : ℕ, ∀ n ≥ N, calls n (modulus n) ≤ C*(n+1)^d := by
  rintro ⟨C,d,N,h⟩
  let n := max N (2^(3*(7*d+C+5)))
  exact (not_lt_of_ge (h n (le_max_left _ _)))
    (exceeds_polynomial C d n (modulus n) (le_max_right _ _)).2

end GraphCounts.BitLayer.OnePass.Cut
