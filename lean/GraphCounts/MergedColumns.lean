import GraphCounts.ColumnMachine

/-! Relate the single-column algorithm to the original merged decoder.
The outer loop over cycle counts disappears from the resulting sum. -/
namespace GraphCounts.While.Params
open Decode Mark.Joint Finset
variable {k : ℕ} (n : Fin k → ℕ) (u : Target k)

theorem row_eq (j : Cycles n) :
    let s := u.select (tagsFor n) (indices k) (full (marks n) (planSize n) j.val)
    (∑ x ∈ s.cells, directDigit a (planSize n) j.val (stretchFactor (planSize n))
      (marks n) (s.mult x) (s.gcdSum x) (s.orbit x)) =
    ∑ x : HistogramIndex n, entry n u j.val x.1.val (multiplicities x) (sums x) := by
  intro s
  have h1 : 1 ∈ marks n := by simp [marks,planMarks]
  have h2 : 2 ∈ marks n := by simp [marks,planMarks]
  let F := fun x : HistogramIndex n => entry n u j.val x.1.val (multiplicities x) (sums x)
  trans ∑ x ∈ s.cells, F x
  · apply sum_congr rfl
    intro x hx
    have ok : u.accepts (tagsFor n) (indices k) j.val x.1.val (multiplicities x) (sums x) :=
      (mem_filter.mp hx).2
    rw [digit_eq]
    unfold F entry
    rw [if_pos ok]
    exact unweighted_correct _ _ (concrete_radix _).1 (concrete_radix _).2
      (Nat.le_of_lt_succ j.isLt) (List.nodup_dedup _) h1 h2 (s.unitSum x hx)
      (s.valid x hx) _ (fun _ => rfl) _
  · refine sum_subset (subset_univ _) ?_
    intro x _ out
    unfold F entry
    split
    · next ok =>
      by_contra h
      have good := cell_feasible h1 (marks_pos n) h
      apply out
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,good.1,
        fun d hd => ⟨marks_pos n d hd,good.2 d hd⟩⟩,ok⟩
    · rfl

theorem merged_columns :
    directMerged a n u =
      ∑ x : HistogramIndex n, column n u x.1.val (multiplicities x) (sums x) := by
  unfold directMerged
  dsimp only
  simp_rw [row_eq n u]
  rw [sum_comm]
  exact sum_congr rfl (fun x _ => column_eq n u x.1.val (multiplicities x) (sums x))

end GraphCounts.While.Params
