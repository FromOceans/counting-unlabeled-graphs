import GraphCounts.PrimePhiAverage

/-! A telescoping majorant. A shift by L reduces the whole sum
to the logarithm of a central binomial coefficient. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset Decode
open scoped Classical
noncomputable section

open Real

def slide (L j : ℕ) := log (((j:ℝ)+1+L)/(j+1))

theorem slide_nonneg (L j : ℕ) : 0 ≤ slide L j := by
  apply log_nonneg
  rw [le_div_iff₀ (by positivity)]
  simp

theorem slide_initial (L : ℕ) :
    ∑ j ∈ range L, slide L j ≤ 2*L*log 2 := by
  let f (j : ℕ) := ((j:ℝ)+1+L)/(j+1)
  have pos (j : ℕ) : 0 < f j := by unfold f; positivity
  have a : (∏ j ∈ range L, (j+1)) = L.factorial := by
    clear pos f
    induction L with
    | zero => simp
    | succ L ih => rw [prod_range_succ,ih,Nat.factorial_succ,mul_comm]
  have c : (∏ j ∈ range L, (j+1+L)) = (L+L).choose L * L.factorial := by
    apply Nat.mul_left_cancel (Nat.factorial_pos L)
    rw [show (∏ j ∈ range L, (j+1+L)) = (L+1).ascFactorial L by
      rw [Nat.ascFactorial_eq_prod_range]; apply prod_congr rfl; intros; omega,
      Nat.factorial_mul_ascFactorial,mul_comm L.factorial,
      Nat.mul_assoc]
    simpa [mul_assoc] using (Nat.choose_mul_factorial_mul_factorial
      (show L ≤ L+L by omega)).symm
  have z : (∏ j ∈ range L, f j) = ((L+L).choose L : ℝ) := by
    unfold f
    rw [prod_div_distrib,div_eq_iff (by apply ne_of_gt; exact prod_pos fun _ _ => by positivity)]
    simpa only [Nat.cast_prod,Nat.cast_add,Nat.cast_mul,Nat.cast_one] using
      congrArg (Nat.cast (R := ℝ)) (show (∏ j ∈ range L, (j+1+L)) =
        (L+L).choose L * ∏ j ∈ range L, (j+1) from by rw [a,c])
  change (∑ j ∈ range L, log (f j)) ≤ _
  rw [← log_prod _ _ (fun i _ => (pos i).ne')]
  have h : (∏ j ∈ range L, f j) ≤ (2:ℝ)^(L+L) := by
    rw [z]
    exact_mod_cast Nat.choose_le_two_pow (L+L) L
  apply le_trans (log_le_log (prod_pos fun j _ => pos j) h)
  rw [log_pow,Nat.cast_add]
  exact le_of_eq (by ring)

theorem slide_total (L n : ℕ) :
    ∑ j ∈ range n, (slide L j - slide L (L+j)) ≤ 2*L*log 2 := by
  have z := sum_range_add (slide L) n L
  rw [add_comm n L,sum_range_add] at z
  have p : 0 ≤ ∑ j ∈ range L, slide L (n+j) := sum_nonneg fun j _ => slide_nonneg L _
  rw [sum_sub_distrib]
  linarith [slide_initial L]

end
end GraphCounts.BitLayer.OnePass.Cut
