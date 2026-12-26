import GraphCounts.PrimeWindows

/-! Round the real moment bound up to an integer number of bits. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset
noncomputable section

def windowFee (d q : ℕ) := 2*(1+8*(2*d).size+32*(2^q/q+1))

theorem exp_budget (x : ℝ) (B : ℕ) (h : 2*x ≤ B) : Real.exp x ≤ 2^B := by
  have p : Real.exp (1/2) ≤ 2 := by
    have a := Real.add_one_le_exp (-(1/2))
    rw [Real.exp_neg] at a
    have y : (2:ℝ)⁻¹ ≤ (Real.exp (1/2))⁻¹ := by linarith
    exact (inv_le_inv₀ (by positivity) (by positivity)).mp y
  apply le_trans _ (pow_le_pow_left₀ (Real.exp_pos _).le p B)
  rw [← Real.exp_nat_mul,Real.exp_le_exp]
  linarith

theorem fee_ok {d e q : ℕ} (u : 0 < e) (v : 0 < q) (b : e ≤ 2*d) :
    Real.exp (tiltCost e (q*e)) ≤ 2^windowFee d q := by
  apply exp_budget
  have l : (e.size : ℝ) ≤ (2*d).size := by exact_mod_cast Nat.size_le_size b
  have a : (2:ℝ)^q/q ≤ ((2^q/q:ℕ):ℝ)+1 := by
    apply (div_le_iff₀ (by positivity : (0:ℝ) < q)).mpr
    have t := (Nat.lt_mul_div_succ (2^q) v).le
    rw [mul_comm] at t
    exact_mod_cast t
  have z := charge_windows u v
  rw [windowFee]
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one]
  rw [mul_div_assoc] at z
  linarith

theorem squarefree_lift {e r t : ℕ} {S : Finset ℕ} (u : 0 < e)
    (z : Squarefree r) (j : r ∣ t) (s : r.primeFactors ⊆ S) :
    r ≤ tilt (ticket e) S t ^ e := by
  unfold tilt
  rw [← prod_pow]
  apply le_trans _ (prod_le_prod_of_subset_of_one_le' s ?_)
  · conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree z]
    apply prod_le_prod'
    intro p hp
    rw [if_pos ((Nat.dvd_of_mem_primeFactors hp).trans j)]
    exact ticket_ge u p
  · intro p _ _
    split
    · unfold ticket; exact Nat.one_le_pow _ _ (by positivity)
    · simp

theorem moment_card {U d k i e q : ℕ} {T : Finset ℕ}
    (u : 0 < e) (v : 0 < q) (b : e ≤ 2*d) (a : T ⊆ Icc 1 (U*2^(k-i)))
    (y : ∀ t ∈ T, 2^(k-i+windowFee d q) ≤
      tilt (ticket e) (smallPrimes (2^(q*e))) t) : T.card ≤ U := by
  let S := smallPrimes (2^(q*e))
  have p : ∀ r ∈ S, Nat.Prime r := fun _ h => (mem_filter.mp h).2
  have z : (T.card : ℝ)*2^(k-i+windowFee d q) ≤ (U:ℝ)*2^(k-i+windowFee d q) := by
    calc
      _ = ∑ _ ∈ T, (2:ℝ)^(k-i+windowFee d q) := by simp
      _ ≤ ∑ t ∈ T, (tilt (ticket e) S t : ℝ) :=
        sum_le_sum (fun t ht => by exact_mod_cast y t ht)
      _ ≤ mass (ticket e) S (U*2^(k-i)) := sum_le_sum_of_subset_of_nonneg a
        (fun _ _ _ => Nat.cast_nonneg _)
      _ ≤ _ := (mass_le _ p _).trans (by
        rw [pow_add,← mul_assoc,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
        exact mul_le_mul_of_nonneg_left (fee_ok u v b) (by positivity))
  exact_mod_cast le_of_mul_le_mul_right z (by positivity)

end
end GraphCounts.BitLayer.OnePass.Cut
