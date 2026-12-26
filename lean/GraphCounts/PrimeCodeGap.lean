import GraphCounts.PrimeCodeParity

/-! All coordinates where the parities differ contribute to the gap. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset Decode
open scoped Classical
noncomputable section

open Extremal

theorem several_gaps {n d : ℕ} {R U : Histogram} {D : Finset ℕ}
    (r : bounded n R) (u : bounded n U) (sub : D ⊆ range (n+1))
    (h : ∀ i ∈ D, d ≤ i.totient ∧ mult i R.toList ≠ mult i U.toList) :
    2*G R.toList U.toList + D.card*d ≤ G R.toList R.toList + G U.toList U.toList := by
  have a : D.card*d = ∑ i ∈ range (n+1), if i ∈ D then d else 0 := by
    rw [← sum_filter,show (range (n+1)).filter (· ∈ D) = D by
      ext i; simp only [mem_filter]; exact and_iff_right_of_imp (@sub i)]
    simp
  rw [a,← gram_list _ _ u,← gram_list _ _ r,← gram_list _ _ u,mul_sum,
    ← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  by_cases b : i ∈ D
  · rw [if_pos b]
    obtain ⟨l,z⟩ := h i b
    have y : 2*(mult i U.toList * mult i R.toList)+1 ≤
        mult i R.toList * mult i R.toList + mult i U.toList * mult i U.toList := by
      rcases lt_or_gt_of_ne z with v|v <;> nlinarith
    nlinarith only [l,Nat.mul_le_mul_left i.totient y]
  · rw [if_neg b]
    have y : 2*(mult i U.toList * mult i R.toList) ≤
        mult i R.toList * mult i R.toList + mult i U.toList * mult i U.toList := by
      rcases le_total (mult i R.toList) (mult i U.toList) with v|v <;> nlinarith
    nlinarith only [Nat.mul_le_mul_left i.totient y]

theorem coded_gap {n m e r : ℕ} {R U : Histogram} {T : Finset ℕ}
    (p : bounded n R) (q : bounded n U) (size : 5*r ≤ m)
    (sub : ∀ i ∈ T, i ≤ n) (big : ∀ i ∈ T, 2*m+4*e+1 ≤ i.totient)
    (sep : r < (symmDiff (paritySet T R) (paritySet T U)).card) :
    2*G R.toList U.toList + (2*r+4*(e*r)+1) ≤ G R.toList R.toList + G U.toList U.toList := by
  let D := symmDiff (paritySet T R) (paritySet T U)
  have y : D ⊆ T := symmDiff_subset_union.trans (union_subset (filter_subset _ _) (filter_subset _ _))
  have z (i : ℕ) (hi : i ∈ D) : 2*m+4*e+1 ≤ i.totient ∧ mult i R.toList ≠ mult i U.toList := by
    refine ⟨big i (y hi),?_⟩
    intro e
    have a : i ∈ paritySet T R ↔ i ∈ paritySet T U := by simp only [paritySet,mem_filter,e]
    rcases mem_symmDiff.mp hi with ⟨c,f⟩|⟨c,f⟩
    · exact f (a.mp c)
    · exact f (a.mpr c)
  apply le_trans _ (several_gaps p q (fun i hi => mem_range.mpr (Nat.lt_succ_of_le (sub i (y hi)))) z)
  apply Nat.add_le_add_left
  apply le_trans _ (Nat.mul_le_mul_right _ (show r+1 ≤ D.card from sep))
  nlinarith

end
end GraphCounts.BitLayer.OnePass.Cut
