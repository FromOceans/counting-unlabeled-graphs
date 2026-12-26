import GraphCounts.PrimeMissingMoment

/-! A single rational scale works for every permitted multiplicity.
Overflow of one coordinate will be rejected before this estimate. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset Decode
open scoped Classical
noncomputable section


def onetail (d k s : ℕ) : ℚ :=
  ∑ j : Fin (d+1), missingDual d k j * samplePoint j ^ s

def momentBound (d : ℕ) :=
  ∑ k ∈ range (d+2), ∑ s ∈ range ((d+1)^2+1), |onetail d k s|

theorem leak_scale (d : ℕ) {ε : ℚ} (p : 0 < ε) :
    ∃ δ : ℚ, 0 < δ ∧ ∀ k s : ℕ, s ≠ 1 → k+s ≤ (d+1)^2 →
      |δ^(k+s)/δ^(d+1)*onetail d k s - (if d+1 = k+s then 1 else 0)| ≤ ε := by
  let C := momentBound d
  have c : 0 ≤ C := by unfold C momentBound; positivity
  let δ := min 1 (ε/(C+1))
  have y : 0 < δ := by unfold δ; positivity
  have a : δ ≤ 1 := min_le_left _ _
  have b : δ*(C+1) ≤ ε := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  refine ⟨δ,y,?_⟩
  intro k s h z
  by_cases f : s ≤ d+1
  · rw [onetail,missing_moment k h f]
    by_cases r : d+1 = k+s
    · rw [if_pos r.symm,if_pos r,← r,div_self (by positivity)]
      simpa using p.le
    · simpa [r,Ne.symm r] using p.le
  have t : d+1 < k+s := by omega
  rw [if_neg t.ne,sub_zero,abs_mul,abs_of_pos (by positivity)]
  by_cases l : k ≤ d+1
  · have g : |onetail d k s| ≤ C := by
      apply le_trans _ (single_le_sum
        (f := fun k => ∑ s ∈ range ((d+1)^2+1), |onetail d k s|)
        (fun _ _ => by positivity) (mem_range.mpr (show k < d+2 by omega)))
      exact single_le_sum (f := fun i => |onetail d k i|) (fun _ _ => abs_nonneg _)
        (mem_range.mpr (by omega))
    have w : δ^(k+s)/δ^(d+1) ≤ δ := by
      rw [div_le_iff₀ (by positivity),← pow_succ']
      exact pow_le_pow_of_le_one y.le a t
    exact (mul_le_mul w (g.trans (by linarith : C ≤ C+1)) (abs_nonneg _) y.le).trans b
  · have u : ∀ j, nonzeroDual d k j = 0 := by simp [nonzeroDual,show ¬k+2 ≤ d+1 by omega]
    have m : onetail d k s = 0 := by
      unfold onetail
      rw [Fin.sum_univ_succ]
      simp [missingDual,u,show k ≠ d+1 by omega]
    simpa [m] using p.le

end
end GraphCounts.BitLayer.OnePass.Cut
