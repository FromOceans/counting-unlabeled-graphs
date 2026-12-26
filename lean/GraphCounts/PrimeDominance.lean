import GraphCounts.PrimeGap

/-! A scaled diagonal dominance test. Work over the rationals,
so the diagonal change of scale can use integer powers of two. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset Decode
open scoped Classical
noncomputable section


variable {ι : Type} [Fintype ι]

theorem scaled_full_rank (A : Matrix ι ι ℚ) (w : ι → ℚ)
    (pos : ∀ i, 0 < w i) (diag : ∀ j, 0 < A j j)
    (off : ∀ i j, i ≠ j → Fintype.card ι * |A i j| * w j ≤ w i * A j j) :
    Fintype.card ι ≤ A.rank := by
  classical
  apply ge_of_eq
  apply LinearIndependent.rank_matrix
  rw [Fintype.linearIndependent_iff]
  intro c e r
  by_contra ne
  obtain ⟨j,_,top⟩ := exists_max_image univ (fun i => |c i| * w i) ⟨r,mem_univ _⟩
  have p : 0 < |c j| * w j := lt_of_lt_of_le
    (mul_pos (abs_pos.mpr ne) (pos r)) (top r (mem_univ _))
  have u : 0 < |c j| := pos_of_mul_pos_left p (pos j).le
  have a : 0 < |c j| * A j j := mul_pos u (diag j)
  let S := univ.erase j
  have y : (∑ i ∈ S, c i * A i j) = -(c j * A j j) := by
    have g := congrFun e j
    simp only [sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,Matrix.row_apply] at g
    rw [← add_sum_erase _ _ (mem_univ j)] at g
    exact eq_neg_of_add_eq_zero_right g
  have t : (Fintype.card ι : ℚ) * (|c j| * A j j) ≤
      ∑ i ∈ S, (|c j| * A j j) := by
    calc
      _ = (Fintype.card ι : ℚ) * |∑ i ∈ S, c i * A i j| := by
        rw [y,abs_neg,abs_mul,abs_of_pos (diag j)]
      _ ≤ (Fintype.card ι : ℚ) * ∑ i ∈ S, |c i * A i j| :=
        mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity)
      _ ≤ _ := by
        rw [mul_sum]
        apply sum_le_sum
        intro i hi
        rw [abs_mul]
        apply le_of_mul_le_mul_right _ (pos j)
        calc
          _ = |c i| * (Fintype.card ι * |A i j| * w j) := by ring
          _ ≤ |c i| * (w i * A j j) := mul_le_mul_of_nonneg_left
            (off i j (mem_erase.mp hi).1) (abs_nonneg _)
          _ = |c i| * w i * A j j := by ring
          _ ≤ |c j| * w j * A j j := mul_le_mul_of_nonneg_right (top i (mem_univ _)) (diag j).le
          _ = _ := by ring
  rw [sum_const,nsmul_eq_mul] at t
  have b : S.card < Fintype.card ι := by
    rw [← card_univ]
    exact card_erase_lt_of_mem (mem_univ j)
  exact (not_lt_of_ge t) (mul_lt_mul_of_pos_right (by exact_mod_cast b) a)

end
end GraphCounts.BitLayer.OnePass.Cut
