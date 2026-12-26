import GraphCounts.PrimeRoundPlan

/-! Replacing totient weights by ordinary lengths costs only a
bit-length factor. All comparisons are integral. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset Decode
open scoped Classical
noncomputable section


theorem prime_ratio (A : Finset ℕ) (h : ∀ p ∈ A, 2 ≤ p) :
    ∏ p ∈ A, p ≤ (A.card+1) * ∏ p ∈ A, (p-1) := by
  induction A using Finset.induction_on_max with
  | h0 => simp
  | step a s lt ih =>
    have v := h a (mem_insert_self _ _)
    have g : ∀ p ∈ s, 2 ≤ p := fun p w => h p (mem_insert_of_mem w)
    have e : a ∉ s := fun w => lt_irrefl _ (lt a w)
    have b := card_le_card (show s ⊆ Ico 2 a from fun p w => mem_Ico.mpr ⟨g p w,lt p w⟩)
    rw [Nat.card_Ico] at b
    have m : a*(s.card+1) ≤ (s.card+1+1)*(a-1) := by
      nlinarith [Nat.sub_add_cancel (show 1 ≤ a by omega), show s.card+2 ≤ a by omega]
    rw [prod_insert e,prod_insert e,card_insert_of_notMem e]
    apply (Nat.mul_le_mul_left a (ih g)).trans
    rw [← mul_assoc,← mul_assoc]
    exact Nat.mul_le_mul_right _ m

theorem length_totient {d S : ℕ} (a : 0 < d) (b : d ≤ S) :
    d ≤ (S.size+1)*d.totient := by
  have v (p) (w : p ∈ d.primeFactors) := (Nat.prime_of_mem_primeFactors w).two_le
  have k : 2^d.primeFactors.card ≤ d := by
    apply le_trans _ (Nat.le_of_dvd a (Nat.prod_primeFactors_dvd d))
    simpa using prod_le_prod' (s := d.primeFactors) (f := fun _ => 2) (g := id) v
  have y : d.primeFactors.card ≤ S.size :=
    le_of_not_gt fun z => not_le_of_gt (k.trans_lt (b.trans_lt (Nat.lt_size_self S)))
      (Nat.pow_le_pow_right (by decide) z.le)
  have m : 0 < ∏ p ∈ d.primeFactors, (p-1) := prod_pos fun p w => by have := v p w; omega
  apply Nat.le_of_mul_le_mul_right _ m
  rw [← Nat.totient_mul_prod_primeFactors]
  apply (Nat.mul_le_mul_left _ (prime_ratio _ v)).trans
  rw [← mul_assoc,mul_comm d.totient]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.succ_le_succ y))

end
end GraphCounts.BitLayer.OnePass.Cut
