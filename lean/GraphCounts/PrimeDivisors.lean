import GraphCounts.PrimeGrowth
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.Factorization.Basic

/-! Two elementary exceptional sets, estimated by the same dyadic sum. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset

theorem dyadic_sum (X b : ℕ) : (∑ d ∈ range (2^b), X/d) ≤ b*X := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [pow_succ,mul_two,sum_range_add,Nat.succ_mul]
    apply Nat.add_le_add ih
    apply (sum_le_card_nsmul _ _ (X/2^b) (fun i _ =>
      Nat.div_le_div_left (Nat.le_add_right _ _) (by positivity))).trans
    rw [card_range,nsmul_eq_mul]
    exact Nat.mul_div_le _ _

theorem floor_sum (X : ℕ) : (∑ d ∈ range (X+1), X/d) ≤ X.size*X :=
  (sum_le_sum_of_subset (range_mono (Nat.lt_size_self X))).trans (dyadic_sum X X.size)

theorem divisor_sum (X : ℕ) :
    (∑ t ∈ range (X+1), t.divisors.card) ≤ X.size*X := by
  apply le_trans _ (floor_sum X)
  have f (t : ℕ) (h : t ∈ range (X+1)) :
      t.divisors = (range (X+1)).filter fun d => t ≠ 0 ∧ d ∣ t := by
    ext d
    rw [Nat.mem_divisors,mem_filter,mem_range]
    exact ⟨fun ⟨u,v⟩ => ⟨(Nat.le_of_dvd (Nat.pos_of_ne_zero v) u).trans_lt (mem_range.mp h),v,u⟩,
      fun ⟨_,v,u⟩ => ⟨u,v⟩⟩
  apply le_of_eq
  calc
    _ = ∑ t ∈ range (X+1), ∑ d ∈ range (X+1), if t ≠ 0 ∧ d ∣ t then 1 else 0 := by
      apply sum_congr rfl
      intro t h
      rw [f t h,card_filter]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro d _
      rw [← card_filter,Nat.card_multiples']

def manyDivisors (X A : ℕ) := (range (X+1)).filter fun t => A ≤ t.divisors.card

def bigSquares (X A : ℕ) :=
  ((range (X+1)).filter fun d => A ≤ d).biUnion fun d =>
    (range (X+1)).filter fun t => t ≠ 0 ∧ d^2 ∣ t

theorem many_bound (X A : ℕ) : (manyDivisors X A).card * A ≤ X.size*X := by
  apply le_trans _ (divisor_sum X)
  rw [show (manyDivisors X A).card * A = ∑ _ ∈ manyDivisors X A, A by simp]
  apply le_trans _ (sum_le_sum_of_subset (filter_subset (fun t => A ≤ t.divisors.card) _))
  exact sum_le_sum (fun _ ht => (mem_filter.mp ht).2)

theorem square_count (X A : ℕ) : (bigSquares X A).card * A ≤ X.size*X := by
  unfold bigSquares
  apply (Nat.mul_le_mul_right A card_biUnion_le).trans
  rw [sum_mul]
  apply le_trans _ (floor_sum X)
  apply le_trans _ (sum_le_sum_of_subset (filter_subset (fun d => A ≤ d) _))
  apply sum_le_sum
  intro d hd
  rw [Nat.card_multiples',sq,← Nat.div_div_eq_div_mul]
  exact (Nat.mul_le_mul_left _ (mem_filter.mp hd).2).trans (Nat.div_mul_le_self _ _)

end GraphCounts.BitLayer.OnePass.Cut
