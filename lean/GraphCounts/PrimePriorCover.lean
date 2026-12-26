import GraphCounts.PrimePriorIdentity

/-! A local bound on the weighted replacement cost forces one
normalized term to give substantial mass to the partition. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset Decode
open scoped Classical
noncomputable section


open Real

variable {n s : ℕ} {f : Fin s → ℕ → ℕ → ℚ} {ε : ℚ} {w : ℕ → ℕ → ℝ}

theorem prior_cover (p : Nat.Partition n)
    (h : TestsWithin n ε f) (a : 0 ≤ ε) (l : ε < 1)
    (b : ∀ j i k, 0 ≤ f j i k) (D : ℕ → ℝ)
    (g : ∀ i ∈ Icc 1 n, ∀ y, 0 < w i y) (v : ∀ i ∈ Icc 1 n, 0 < D i)
    (t : ∀ i ∈ Icc 1 n, ((ε:ℝ)/(1-ε)) * (∑ y ∈ alternatives n i p.parts.toList, w i y) ≤
      (D i - 1) * w i (p.parts.toList.count i)) :
    ∃ j, 1 ≤ priorMass (weightedTerm f w j) p * ∏ i ∈ Icc 1 n, D i := by
  let A := fun j => (termAt f p j : ℝ)
  have an (j) : 0 ≤ A j := Rat.cast_nonneg.mpr (prod_nonneg fun _ _ => b _ _ _)
  have u : 0 < ∑ j, A j := by
    unfold A
    rw [← Rat.cast_sum]
    exact_mod_cast (lt_of_lt_of_le (by linarith : 0 < 1-ε) (valid_total h p))
  have y (j) (i) (z : i ∈ Icc 1 n) : 0 ≤ rowCost f w D p j i := by
    apply div_nonneg _ (mul_pos (g i z _) (v i z)).le
    apply sum_nonneg
    exact fun k _ => mul_nonneg (g i z k).le
      (Rat.cast_nonneg.mpr (prod_nonneg fun _ _ => b _ _ _))
  obtain ⟨j,c,r⟩ := pick_prior (Icc 1 n) A (rowCost f w D p) an y u
    (fun i z => row_budget p h a l z (g i z) (v i z) (t i z))
  refine ⟨j,?_⟩
  let Z := priorTotal n (weightedTerm f w j)
  let H := ∏ i ∈ Icc 1 n, weightedTerm f w j i (p.parts.toList.count i)
  let U := ∏ i ∈ Icc 1 n, D i
  have hz : 0 < Z := weighted_pos b p j g c
  have hn : 0 ≤ H := prod_nonneg (fun i z => weighted_nonneg b j (g i z) _)
  have un : 0 ≤ U := prod_nonneg (fun i z => (v i z).le)
  have e := prod_congr (s₁ := Icc 1 n) (s₂ := Icc 1 n) rfl
    (fun i z => row_identity f p j z (g i z) (v i z))
  simp only [prod_mul_distrib,prod_const] at e
  change (∏ i ∈ Icc 1 n, rowCost f w D p j i)*(H*U) = A j ^ (Icc 1 n).card * Z at e
  change 1 ≤ H/Z*U
  rw [div_mul_eq_mul_div,le_div_iff₀ hz,one_mul]
  apply le_of_mul_le_mul_left _ (pow_pos c (Icc 1 n).card)
  rw [← e]
  exact mul_le_mul_of_nonneg_right r (mul_nonneg hn un)

theorem prior_count (n : ℕ) (b : ∀ j i k, 0 ≤ f j i k)
    (g : ∀ i ∈ Icc 1 n, ∀ y, 0 < w i y) {C : ℝ} (z : 0 ≤ C)
    (t : ∀ p : Nat.Partition n, ∃ j, 1 ≤ priorMass (weightedTerm f w j) p * C) :
    (Fintype.card (Nat.Partition n) : ℝ) ≤ s*C := by
  have v (j) (p : Nat.Partition n) : 0 ≤ priorMass (weightedTerm f w j) p :=
    div_nonneg (prod_nonneg fun i l => weighted_nonneg b j (g i l) _)
      (prod_nonneg fun i l => sum_nonneg fun _ _ => weighted_nonneg b j (g i l) _)
  have m (p : Nat.Partition n) : 1 ≤ ∑ j, priorMass (weightedTerm f w j) p * C := by
    obtain ⟨j,k⟩ := t p
    exact k.trans (single_le_sum (f := fun j => priorMass (weightedTerm f w j) p * C)
      (fun j _ => mul_nonneg (v j p) z) (mem_univ j))
  have r := sum_le_sum (s := univ) (fun p _ => m p)
  rw [sum_comm,sum_const,card_univ,nsmul_eq_mul,mul_one] at r
  apply r.trans
  have q (j : Fin s) : ∑ p : Nat.Partition n, priorMass (weightedTerm f w j) p * C ≤ C := by
    rw [← sum_mul]
    exact mul_le_of_le_one_left z (prior_sum n (fun i l => weighted_nonneg b j (g i l)))
  simpa using sum_le_card_nsmul univ _ _ (fun j _ => q j)

end
end GraphCounts.BitLayer.OnePass.Cut
