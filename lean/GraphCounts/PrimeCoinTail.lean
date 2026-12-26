import GraphCounts.PrimeResidueScaled

/-! A one-sided bound for a single binomial atom. It follows from
the finite binomial expansion without a probability space. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset Decode
open scoped Classical
noncomputable section


open Real

variable {M x r : ℕ} {a : ℝ}

def fairAtom (M x : ℕ) : ℝ := (M.choose x : ℝ)/2^M

theorem coin_exp_upper (h : 0 ≤ a) : exp (-a) ≤ 1-a+a^2 := by
  rw [exp_neg,← one_div,div_le_iff₀ (exp_pos _)]
  have w : 0 ≤ 1-a+a^2 := by nlinarith [sq_nonneg (a-1/2)]
  exact le_trans (by nlinarith [show 0 ≤ a^3 by positivity])
    (mul_le_mul_of_nonneg_left (add_one_le_exp a) w)

theorem coin_moment (M x : ℕ) (a : ℝ) :
    exp (-a*x) * fairAtom M x ≤ ((exp (-a)+1)/2)^M := by
  unfold fairAtom
  rw [← mul_div_assoc,div_pow]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [add_pow]
  by_cases y : x ≤ M
  · have g := single_le_sum (f := fun j => exp (-a)^j * (1:ℝ)^(M-j) * (M.choose j:ℝ))
      (fun _ _ => by positivity) (mem_range.mpr (Nat.lt_succ_of_le y))
    rw [mul_comm (-a),exp_nat_mul]
    simpa only [one_pow,mul_one] using g
  · rw [Nat.choose_eq_zero_of_lt (by omega : M < x),Nat.cast_zero,mul_zero]
    exact sum_nonneg fun _ _ => by positivity

theorem coin_lower_tail (h : 0 ≤ a) (t : 2*(x:ℝ) ≤ (1-a)*M) :
    fairAtom M x ≤ exp (-(a^2)*M/8) := by
  let b := a/2
  have p : 0 ≤ b := by unfold b; positivity
  have m : (exp (-b)+1)/2 ≤ exp ((-b+b^2)/2) := by
    linarith [coin_exp_upper p,add_one_le_exp ((-b+b^2)/2)]
  apply le_of_mul_le_mul_left _ (exp_pos (-b*x))
  apply (coin_moment M x b).trans
  apply (pow_le_pow_left₀ (by positivity) m M).trans
  rw [← exp_nat_mul,← exp_add,exp_le_exp]
  unfold b
  linarith only [mul_le_mul_of_nonneg_left t h]

end
end GraphCounts.BitLayer.OnePass.Cut
