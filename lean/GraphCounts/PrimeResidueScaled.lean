import GraphCounts.PrimeResidueCover

/-! Balance the losses on the legal and illegal slices. Each
accepting projection contributes exactly one over (number of primes + k). -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset Decode
open scoped Classical
noncomputable section


variable {n q d k : ℕ} {L : List ℕ} {P : Finset ℕ}

def balancedFactor (n k : ℕ) (P : Finset ℕ) (t : ProjectionIndex n P) (i y : ℕ) : ℚ :=
  (if i = 1 then 1/((P.card:ℚ)+k) else 1) * keyBit n t.1.val t.2.val i y

theorem balanced_sum (v : 0 < n) (u : OnMenu n L) (P : Finset ℕ) (k : ℕ) :
    (∑ t : ProjectionIndex n P, ∏ i ∈ Icc 1 n, balancedFactor n k P t i (L.count i)) =
      ((passed P n L).card:ℚ)/(P.card+k:ℚ) := by
  rw [Fintype.sum_sigma]
  simp only [balancedFactor,prod_mul_distrib,prod_ite_eq',
    if_pos (show 1 ∈ Icc 1 n from mem_Icc.mpr ⟨le_rfl,v⟩),← mul_sum,one_projection u]
  rw [← sum_subtype P (fun _ => Iff.rfl) (fun q => if passesKey n q L then (1:ℚ) else 0),
    ← sum_filter,sum_const,nsmul_eq_mul,mul_one,passed]
  ring

theorem balanced_projection (v : 0 < n) (a : 0 < k) (p : ∀ q ∈ P, q.Prime)
    (b : ∀ S ⊆ P, S.card = k+1 → k*n < ∏ q ∈ S, q) :
    ∃ s : ℕ, s = ∑ q ∈ P, (residueKeys n q).card ∧
      (∀ z : ℝ, 0 < z → z < 1 → (s:ℝ) ≤ (∑ q ∈ P, residueEuler n q z) / z^n) ∧
      ∃ f : Fin s → ℕ → ℕ → ℚ, (∀ j i r, 0 ≤ f j i r) ∧
        TestsWithin n ((k:ℚ)/(P.card+k:ℚ)) f := by
  let E := (Fintype.equivFin (ProjectionIndex n P)).symm
  refine ⟨_,projection_count n P,?_,fun j => balancedFactor n k P (E j),?_,?_⟩
  · intro z h t
    rw [projection_count,Nat.cast_sum]
    apply le_trans (sum_le_sum (s := P) (fun q _ => residue_bound n q h t))
    simp only [div_eq_mul_inv,sum_mul,le_refl]
  · intro j i r
    dsimp only [balancedFactor,keyBit]
    split_ifs <;> positivity
  · intro L u
    let G := fun t => ∏ i ∈ Icc 1 n, balancedFactor n k P t i (L.count i)
    change |(∑ j, G (E j)) - _| ≤ _
    rw [Equiv.sum_comp E G]
    unfold G
    rw [balanced_sum v u]
    have g : 0 < (P.card+k:ℚ) := by positivity
    by_cases h : n = L.sum
    · have e : passed P n L = P := filter_eq_self.mpr fun q _ => legal_pass u h q
      rw [if_pos h,e,show (P.card:ℚ)/(P.card+k:ℚ) - 1 = -((k:ℚ)/(P.card+k:ℚ)) by
        field_simp; ring,abs_neg,abs_of_nonneg (by positivity)]
    · rw [if_neg h,sub_zero,abs_of_nonneg (by positivity)]
      exact div_le_div_of_nonneg_right (by exact_mod_cast few_simultaneous u h a p b) g.le

end
end GraphCounts.BitLayer.OnePass.Cut
