import GraphCounts.PrimeResidueProduct

/-! The rational average of the projections is exact at weight n
and has uniform error at most k divided by the number of primes. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset Decode
open scoped Classical
noncomputable section


variable {n q d k : ℕ} {L : List ℕ} {P : Finset ℕ}

theorem projection_error (u : OnMenu n L) (v : 0 < n) (y : P.Nonempty)
    (p : ∀ q ∈ P, q.Prime ∧ d ≤ q) (b : n^2 < d^(k+1)) :
    |((passed P n L).card:ℚ)/P.card - (if n = L.sum then 1 else 0)| ≤ (k:ℚ)/P.card := by
  have g : 0 < (P.card:ℚ) := by exact_mod_cast card_pos.mpr y
  by_cases a : n = L.sum
  · have eq : passed P n L = P := filter_eq_self.mpr fun q _ => legal_pass u a q
    rw [if_pos a,eq,div_self g.ne',sub_self,abs_zero]
    positivity
  · rw [if_neg a,sub_zero,abs_of_nonneg (by positivity)]
    exact div_le_div_of_nonneg_right (by exact_mod_cast few_pass u a v p b) g.le

theorem projection_count (n : ℕ) (P : Finset ℕ) :
    Fintype.card (ProjectionIndex n P) = ∑ q ∈ P, (residueKeys n q).card := by
  rw [Fintype.card_sigma,← sum_attach P (fun q => (residueKeys n q).card)]
  simp only [Fintype.card_coe]; rfl

theorem projection_average (v : 0 < n) (y : P.Nonempty)
    (p : ∀ q ∈ P, q.Prime ∧ d ≤ q) (b : n^2 < d^(k+1)) :
    ∃ s, s = ∑ q ∈ P, (residueKeys n q).card ∧
      ∃ f : Fin s → ℕ → ℕ → ℚ, (∀ j i r, 0 ≤ f j i r) ∧
        TestsWithin n ((k:ℚ)/P.card) f := by
  let E := (Fintype.equivFin (ProjectionIndex n P)).symm
  refine ⟨_,projection_count n P,fun j => projectionFactor n P (E j),
    fun _ _ _ => projection_nonneg _ _ _,?_⟩
  intro L u
  let G := fun t => ∏ i ∈ Icc 1 n, projectionFactor n P t i (L.count i)
  change |(∑ j, G (E j)) - _| ≤ _
  rw [Equiv.sum_comp E G]
  unfold G
  rw [projection_sum v u]
  exact projection_error u v y p b

end
end GraphCounts.BitLayer.OnePass.Cut
