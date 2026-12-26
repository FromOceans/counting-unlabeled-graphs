import GraphCounts.PrimeSandwich
import Mathlib.NumberTheory.Bertrand

/-! A simple explicit obstruction for the specified algorithm.
Every subset of the first k lengths gives a distinct stored key. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset

theorem subsets_fit {k p n : ℕ} (l : k < p) (u : p ≤ 2*k) (b : (k+1)^3 ≤ n) :
    2^k ≤ (smoothBags n p (p+1)).card := by
  have c : (Icc 1 k).card = k := by simp
  have e : (Icc 1 k).powerset.card = 2^k := by rw [card_powerset,c]
  rw [← e]
  apply card_le_card_of_injOn Finset.val
  · intro S h
    have a := mem_powerset.mp h
    apply (smooth_mem (Nat.succ_pos p)).mpr
    constructor
    · have s : S ⊆ range (k+1) := fun i hi =>
        mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp (a hi)).2)
      have z : S.val.sum ≤ ∑ i ∈ range (k+1), i := by
        rw [Finset.sum_val]
        exact sum_le_sum_of_subset s
      have t := sum_range_id_mul_two (k+1)
      rw [Nat.add_sub_cancel] at t
      apply (Nat.mul_le_mul (show p+1 ≤ 2*(k+1) by omega) z).trans
      apply le_trans _ b
      nlinarith only [congrArg (fun j => (k+1)*j) t, Nat.zero_le ((k+1)^2)]
    · intro x hx
      obtain ⟨y,t⟩ := mem_Icc.mp (a hx)
      refine ⟨y,?_⟩
      rcases leading_factor y with r|⟨_,r⟩
      · omega
      · exact (Nat.le_of_dvd y r).trans_lt (t.trans_lt l)
  · exact fun _ _ _ _ h => Finset.val_inj.mp h

theorem cube_bound (n m k : ℕ) (h : 4 ≤ k) (b : (k+1)^3 ≤ n) :
    2^k ≤ (evaluate n m).2.size ∧ 2^k < calls n m := by
  obtain ⟨p,g,l,u⟩ := Nat.exists_prime_lt_and_le_two_mul k (by omega)
  have d := subsets_fit l u b
  have v : 5 ≤ p := by omega
  have t := calls_lower n m g v
  exact ⟨d.trans (cache_lower n m g v),by omega⟩

end GraphCounts.BitLayer.OnePass.Cut
