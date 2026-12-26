import GraphCounts.PrimePriorCover

/-! For vanishing error the logarithmic loss compared to the exact
partition count is little-o of the square root of the order. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset Decode
open scoped Classical
noncomputable section


open Real

variable {n s : ℕ} {f : Fin s → ℕ → ℕ → ℚ} {ε : ℚ} {w : ℕ → ℕ → ℝ}

theorem vanishing_error (h : TestsWithin n ε f) (v : 0 < n)
    (a : 0 ≤ ε) (l : ε ≤ 1/2) (b : ∀ j i k, 0 ≤ f j i k) :
    (Fintype.card (Nat.Partition n) : ℝ) ≤ s * exp (67 * √(n*((ε:ℝ)/(1-ε)))) := by
  by_cases z : ε = 0
  · subst ε
    have k := linear_stability h a (by norm_num) b
    simpa using (show (Fintype.card (Nat.Partition n) : ℝ) ≤ s by exact_mod_cast k)
  have e : 0 < (ε:ℝ) := by exact_mod_cast lt_of_le_of_ne a (Ne.symm z)
  have d : (ε:ℝ) ≤ 1/2 := by simpa using (Rat.cast_le (K := ℝ)).mpr l
  have r : 0 < 1-(ε:ℝ) := by linarith
  let α := (ε:ℝ)/(1-ε)
  let K := √(n*α)
  have a0 : 0 < α := div_pos e r
  have a1 : α ≤ 1 := (div_le_iff₀ r).mpr (by linarith)
  have y : 0 < K := by unfold K; positivity
  have pair (i) (q : i ∈ Icc 1 n) : α = (rootA K i * rootB K n i)^2 := by
    rw [root_pair v y (mem_Icc.mp q).1,show K^2 = n*α from sq_sqrt (by positivity),
      mul_div_cancel_left₀ _ (by positivity)]
  have hA (i) (q : i ∈ Icc 1 n) : 0 < rootA K i := by
    have : 0 < i := (mem_Icc.mp q).1
    unfold rootA; positivity
  have hB (i) (q : i ∈ Icc 1 n) : 0 < rootB K n i := by
    have : 0 < i := (mem_Icc.mp q).1
    unfold rootB; positivity
  have g (i) (q : i ∈ Icc 1 n) (k : ℕ) : 0 < rootPrior K n i k :=
    prior_pos (hA i q) (hB i q) _
  apply prior_count n b g (exp_pos _).le
  intro p
  let D := fun i => exp (rootRate K n i (p.parts.toList.count i))
  obtain ⟨j,t⟩ := prior_cover p h a (by linarith) b D g (fun _ _ => exp_pos _)
    (fun i q => prior_cost (hA i q) (hB i q) a0.le a1 (pair i q) _ _)
  refine ⟨j,t.trans (mul_le_mul_of_nonneg_left ?_ ?_)⟩
  · unfold D
    rw [← exp_sum]
    exact exp_le_exp.mpr (rate_total y v p)
  · exact div_nonneg (prod_nonneg fun i q => weighted_nonneg b j (g i q) _)
      (prod_nonneg fun i q => sum_nonneg fun _ _ => weighted_nonneg b j (g i q) _)

end
end GraphCounts.BitLayer.OnePass.Cut
