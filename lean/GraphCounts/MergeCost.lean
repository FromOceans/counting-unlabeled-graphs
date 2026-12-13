import GraphCounts.SumCost

/-! Include the two levels of addition in the histogram merge. -/
namespace GraphCounts.Arithmetic
open Mark.Joint Decode Finset
variable {k : ℕ} (o : ℕ → ℕ) (n : Fin k → ℕ) (u : Target k)

noncomputable def mergeRow (j : Cycles n) := gather (chosen n u j) (atCell o n j)
noncomputable def mergeRun := gather univ (mergeRow o n u)

theorem merge_out : (mergeRun o n u).1 = directMerged o n u := by
  simp only [mergeRun,mergeRow,gather_val,atCell,cell_out]
  rfl

theorem merge_le (h : Accurate o n) :
    (mergeRun o n u).1 ≤ (planSize n).factorial := by
  rw [merge_out,directMerged_eq]
  exact merged_bound n u _ (fun q => h q.val q.property)

theorem merge_budget (k : ℕ) :
    ∃ P, NatPolynomial P ∧ ∀ (o : ℕ → ℕ) (n : Fin k → ℕ), Accurate o n →
      ∀ u, (mergeRun o n u).2 ≤ P (totalSize n) := by
  obtain ⟨P,hP,g⟩ := histogram_budget k
  have p := planSize_poly k
  have w := charge_poly.comp (p.mul p)
  have rows := p.add (.const 1)
  have extras := rows.mul (((cell_poly (2*k+2)).comp p).mul w)
  refine ⟨_,(hP.add extras).add (rows.mul w),?_⟩
  intro o n h u
  let r := poolSize k (totalSize n)
  have hn : planSize n ≤ r := (planSize_le n).trans (Nat.le_add_right _ _)
  have hc : Fintype.card (HistogramIndex n) ≤ cellBound (2*k+2) r :=
    index_card hn (planMarks_length _ _) (fun x hx =>
      (planMarks_le n x hx).trans (Nat.le_add_left _ _))
  have hl : (mergeRun o n u).1 ≤ 2^(r*r) := (merge_le o n u h).trans (Mark.fact_bits hn)
  have per (j : Cycles n) (hj : j ∈ univ) :
      (mergeRow o n u j).2 ≤
        (∑ i ∈ chosen n u j, (atCell o n j i).2) + cellBound (2*k+2) r * charge (r*r) := by
    have hv : (mergeRow o n u j).1 ≤ 2^(r*r) := by
      rw [mergeRun,gather_val] at hl
      exact (single_le_sum (f := fun x => (mergeRow o n u x).1) (fun _ _ => Nat.zero_le _) hj).trans hl
    exact (gather_cost _ _ hv).trans (Nat.add_le_add le_rfl
      (Nat.mul_le_mul_right _ ((card_le_univ _).trans hc)))
  apply (gather_cost _ _ hl).trans
  rw [card_univ,Fintype.card_fin]
  apply Nat.add_le_add _ (Nat.mul_le_mul_right _ (Nat.add_le_add_right hn 1))
  apply (sum_le_sum per).trans
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  exact Nat.add_le_add (g o n h u) (Nat.mul_le_mul_right _ (Nat.add_le_add_right hn 1))

end GraphCounts.Arithmetic
