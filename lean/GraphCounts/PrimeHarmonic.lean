import GraphCounts.PrimeAsymptotic

/-! An elementary reciprocal prime sum in integer form. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset

def shell (b : ℕ) := smallPrimes (2^(b+1)) \ smallPrimes (2^b)

theorem shell_bounds (b : ℕ) {p : ℕ} (h : p ∈ shell b) :
    Nat.Prime p ∧ 2^b < p ∧ p ≤ 2^(b+1) := by
  obtain ⟨u,v⟩ := mem_sdiff.mp h
  obtain ⟨a,t⟩ := mem_filter.mp u
  refine ⟨t,?_,Nat.le_of_lt_succ (mem_range.mp a)⟩
  by_contra! z
  exact v (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le z),t⟩)

theorem shell_card (b : ℕ) : b*(shell b).card ≤ 4*2^b := by
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  have y : 2^(4*2^b) = 4^(2^(b+1)) := by
    rw [show 4*2^b = 2*2^(b+1) by rw [pow_succ]; ring, pow_mul,show (2:ℕ)^2 = 4 by decide]
  rw [y,pow_mul]
  calc
    _ = ∏ _ ∈ shell b, 2^b := (prod_const _).symm
    _ ≤ ∏ p ∈ shell b, p := prod_le_prod' fun _ h => (shell_bounds b h).2.1.le
    _ ≤ primorial (2^(b+1)) := by
      have d : 0 < primorial (2^(b+1)) :=
        prod_pos fun _ h => (mem_filter.mp h).2.pos
      exact Nat.le_of_dvd d (prod_dvd_prod_of_subset _ _ (fun i => i) sdiff_subset)
    _ ≤ _ := primorial_le_4_pow _

theorem shell_sum (X b : ℕ) (a : 0 < b) : (∑ p ∈ shell b, X/p) ≤ 4*X/b := by
  apply (Nat.le_div_iff_mul_le a).mpr
  rw [mul_comm]
  apply (Nat.mul_le_mul_left _ (sum_le_card_nsmul _ _ (X/2^b)
    (fun p h => Nat.div_le_div_left (shell_bounds b h).2.1.le (by positivity)))).trans
  rw [nsmul_eq_mul,← mul_assoc]
  apply (Nat.mul_le_mul_right _ (shell_card b)).trans
  rw [mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)

theorem prime_sum_aux (X b : ℕ) :
    (∑ p ∈ smallPrimes (2^b), X/p) ≤ X + ∑ i ∈ range b, 4*X/i := by
  induction b with
  | zero =>
    have z : smallPrimes 1 = ∅ := by decide
    simp [z]
  | succ b ih =>
    by_cases a : b = 0
    · subst b
      have z : smallPrimes 2 = {2} := by decide
      simpa [z] using Nat.div_le_self X 2
    have u : smallPrimes (2^b) ⊆ smallPrimes (2^(b+1)) := by
      intro p h
      obtain ⟨v,g⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨range_mono (Nat.succ_le_succ
        (Nat.pow_le_pow_right (by decide) (Nat.le_succ b))) v,g⟩
    rw [← sum_sdiff u,sum_range_succ,← add_assoc,add_comm (X+_)]
    exact Nat.add_le_add (shell_sum _ _ (Nat.pos_of_ne_zero a)) ih

theorem prime_sum (X b : ℕ) :
    (∑ p ∈ smallPrimes (2^b), X/p) ≤ (4*b.size+1)*X := by
  apply (prime_sum_aux X b).trans
  have f := (sum_le_sum_of_subset (f := fun i => 4*X/i)
    (range_mono (Nat.lt_size_self b).le)).trans (dyadic_sum (4*X) b.size)
  exact (Nat.add_le_add_left f X).trans_eq (by ring)

end GraphCounts.BitLayer.OnePass.Cut
