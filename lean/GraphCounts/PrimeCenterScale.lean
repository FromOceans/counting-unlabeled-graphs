import GraphCounts.PrimeCenterProducts

/-! The centered construction leaks quadratically in its scale. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset Decode
open scoped Classical
noncomputable section


variable {d : ℕ} {δ : ℚ} {L : List ℕ}

theorem center_contributions (a : 0 < δ) (p : OnMenu (d+2) L)
    (b : ∀ i ∈ Icc 1 (d+2), L.count i*i ≤ d+2) :
    contributions (centerFactor d δ) L ≤ δ^L.sum/δ^(d+2)*centerBound d := by
  unfold contributions
  simp only [center_local δ p b,abs_mul,abs_of_pos (show 0 < δ^L.sum/δ^(d+2) by positivity)]
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (center_mass_le p b) (by positivity)

theorem center_cost (a : 0 < δ) (v : δ ≤ 1) (p : OnMenu (d+2) L) :
    contributions (centerFactor d δ) L * δ^(d+2) ≤ centerBound d := by
  have w := center_one d
  by_cases b : ∀ i ∈ Icc 1 (d+2), L.count i*i ≤ d+2
  · apply (mul_le_mul_of_nonneg_right (center_contributions a p b)
      (pow_nonneg a.le (d+2))).trans
    rw [mul_right_comm,div_mul_cancel₀ _ (by positivity)]
    exact mul_le_of_le_one_left (by linarith) (pow_le_one₀ a.le v)
  · rw [(center_zero δ p b).2.2,zero_mul]; linarith

theorem center_tests (h : 0 < d) (a : 0 < δ) (v : δ ≤ 1) :
    TestsWithin (d+2) (δ^2 * centerBound d) (centerFactor d δ) := by
  intro L p
  have z := center_one d
  have w : 0 ≤ centerBound d := by linarith
  have y : 0 ≤ δ^2 * centerBound d := by positivity
  by_cases b : ∀ i ∈ Icc 1 (d+2), L.count i*i ≤ d+2
  · by_cases t : L.sum ≤ d+3
    · have r := rest_split (by omega) p
      change |(∑ j, localProd (centerFactor d δ) (Icc 1 (d+2)) L j) - _| ≤ _
      simp only [center_local δ p b]
      rw [← mul_sum,center_exact h _ (rest_gap (d+2) L) (r.le.trans t),r]
      split
      next e => rw [← e,div_self (by positivity)]; simpa using y
      next => simpa using y
    · rw [if_neg (by omega : d+2 ≠ L.sum),sub_zero]
      apply (abs_sum_le_sum_abs _ _).trans
      apply (center_contributions a p b).trans
      apply mul_le_mul_of_nonneg_right _ w
      rw [div_le_iff₀ (by positivity),← pow_add]
      exact pow_le_pow_of_le_one a.le v (by omega)
  · obtain ⟨l,e,_⟩ := center_zero δ p b
    simpa [e,l.ne] using y

end
end GraphCounts.BitLayer.OnePass.Cut
