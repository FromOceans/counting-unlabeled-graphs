import GraphCounts.PrimeCoinTail

/-! A uniform comparison with a downward translate. The estimate
is one-sided and has an explicit additive term for the lower tail. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset Decode
open scoped Classical
noncomputable section


open Real

variable {M x r : ℕ} {a : ℝ}

theorem coin_step (h : 0 ≤ a) (b : a ≤ 1/4) (g : (1-2*a)*M ≤ 2*(x:ℝ)) :
    fairAtom M (x+1) ≤ exp (8*a) * fairAtom M x := by
  have t : ((M-x:ℕ):ℝ) ≤ exp (8*a)*((x:ℝ)+1) := by
    by_cases l : x ≤ M
    · rw [Nat.cast_sub l]
      have z : (M:ℝ) ≤ 4*x := by nlinarith [show 0 ≤ (M:ℝ) by positivity]
      have u : (M:ℝ) - x ≤ (8*a+1)*(x+1) := by
        linarith only [g,mul_le_mul_of_nonneg_left z h,h]
      exact u.trans (mul_le_mul_of_nonneg_right (add_one_le_exp _) (by positivity))
    · rw [Nat.sub_eq_zero_of_le (by omega : M ≤ x),Nat.cast_zero]
      positivity
  unfold fairAtom
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < x+1)
  have e : (M.choose (x+1):ℝ) * (x+1) = (M.choose x:ℝ)*((M-x:ℕ):ℝ) := by
    exact_mod_cast Nat.choose_succ_right_eq M x
  rw [e,mul_comm (exp _),mul_assoc]
  exact mul_le_mul_of_nonneg_left t (by positivity)

theorem coin_steps (h : 0 ≤ a) (b : a ≤ 1/4) (g : (1-2*a)*M ≤ 2*(x:ℝ)) (r : ℕ) :
    fairAtom M (x+r) ≤ exp (8*a*r) * fairAtom M x := by
  induction r with
  | zero => simp
  | succ r ih =>
    have l : (1-2*a)*M ≤ 2*((x+r:ℕ):ℝ) := by rw [Nat.cast_add]; linarith [(Nat.cast_nonneg (α := ℝ) r)]
    apply (coin_step h b l).trans
    apply (mul_le_mul_of_nonneg_left ih (exp_pos _).le).trans_eq
    rw [← mul_assoc,← exp_add,Nat.cast_succ]
    congr 2
    ring

theorem coin_translate (h : 0 < a) (b : a ≤ 1/4) (g : 2*(r:ℝ) ≤ a*M) (x : ℕ) :
    fairAtom M x ≤ exp (8*a*r) * (if r ≤ x then fairAtom M (x-r) else 0)
      + exp (-(a^2)*M/8) := by
  by_cases y : 2*(x:ℝ) ≤ (1-a)*M
  · apply (coin_lower_tail h.le y).trans
    apply le_add_of_nonneg_left
    unfold fairAtom
    split <;> positivity
  · have t : r ≤ x := by
      have v : (r:ℝ) ≤ x := by nlinarith [(Nat.cast_nonneg (α := ℝ) M)]
      exact_mod_cast v
    have w : (1-2*a)*M ≤ 2*((x-r:ℕ):ℝ) := by rw [Nat.cast_sub t]; linarith
    have k := coin_steps h.le b w r
    rw [Nat.sub_add_cancel t] at k
    rw [if_pos t]
    exact k.trans (le_add_of_nonneg_right (exp_pos _).le)

end
end GraphCounts.BitLayer.OnePass.Cut
