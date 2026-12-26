import GraphCounts.PrimePairPack

/-! Distinct histograms with large totients are far apart in the
divisor Gram metric. The supports need not be antichains. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset Decode
open scoped Classical
noncomputable section

open Extremal

theorem gram_gap {n d : ℕ} {R T : Histogram}
    (r : bounded n R) (t : bounded n T) (ne : R ≠ T)
    (h : ∀ i, i ∈ R ∨ i ∈ T → d ≤ i.totient) :
    2 * G R.toList T.toList + d ≤ G R.toList R.toList + G T.toList T.toList := by
  have v : ¬ R.toList.Perm T.toList := by
    intro e
    exact ne (by simpa using Multiset.coe_eq_coe.mpr e)
  obtain ⟨i,u,z⟩ := mult_discrepancy r t v
  have l := h i (u.imp Multiset.mem_toList.mp Multiset.mem_toList.mp)
  have hi := mem_range.mpr (Nat.lt_succ_of_le (u.elim (r i) (t i)).2)
  rw [← gram_list _ _ t,← gram_list _ _ r,← gram_list _ _ t,mul_sum,← sum_add_distrib,
    ← add_sum_erase _ _ hi,← add_sum_erase _ (fun j => j.totient *
      (mult j R.toList * mult j R.toList) + j.totient * (mult j T.toList * mult j T.toList)) hi,
    add_right_comm]
  apply Nat.add_le_add
  · apply le_trans (Nat.add_le_add_left l _)
    have y : 2*(mult i T.toList * mult i R.toList)+1 ≤
        mult i R.toList * mult i R.toList + mult i T.toList * mult i T.toList := by
      rcases lt_or_gt_of_ne z with a|a <;> nlinarith
    nlinarith only [Nat.mul_le_mul_left i.totient y]
  · apply sum_le_sum
    intro j _
    have y : 2*(mult j T.toList * mult j R.toList) ≤
        mult j R.toList * mult j R.toList + mult j T.toList * mult j T.toList := by
      rcases le_total (mult j R.toList) (mult j T.toList) with a|a <;> nlinarith
    nlinarith only [Nat.mul_le_mul_left j.totient y]

end
end GraphCounts.BitLayer.OnePass.Cut
