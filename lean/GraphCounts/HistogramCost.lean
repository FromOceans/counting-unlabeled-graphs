import GraphCounts.DigitCost

/-! Sum the numerical charges over precisely the cells retained by a target. -/
namespace GraphCounts.Arithmetic
open Mark.Joint Decode Finset
variable {k : ℕ} (o : ℕ → ℕ) (n : Fin k → ℕ)

def Accurate := ∀ q ∈ tupleQueries n, o q = a q

theorem valid_cell (h : Accurate o n) (j : Cycles n) (i : HistogramIndex n)
    (hi : i ∈ (full (marks n) (planSize n) j.val).cells) :
    Call.Valid o (root n j i) := by
  have ok := root_valid n (fun q => o q.val) (fun q => h q.val q.property) j i hi
  refine ⟨ok.cycles,ok.nodup,ok.valid,?_⟩
  intro q hq
  exact h q (query_mem j ⟨q,hq⟩)

def atCell (j : Cycles n) (i : HistogramIndex n) :=
  cellRun o (planSize n) j.val (stretchFactor (planSize n)) (marks n)
    (multiplicities i) (sums i) i.1.val

theorem cell_budget (k : ℕ) :
    ∃ P, NatPolynomial P ∧ ∀ (o : ℕ → ℕ) (n : Fin k → ℕ), Accurate o n →
      ∀ (j : Cycles n) (i : HistogramIndex n),
        i ∈ (full (marks n) (planSize n) j.val).cells →
        (atCell o n j i).2 ≤ P (totalSize n) := by
  obtain ⟨A,hA,g⟩ := joint_budget (2*k+2)
  obtain ⟨B,hB,d⟩ := digit_budget
  have p := planSize_poly k
  have t : NatPolynomial (inputBound k) :=
    (((NatPolynomial.const 2).mul (p.mul p)).add (.const 1)).mul p
  refine ⟨_,(hA.comp t).add (hB.comp p),?_⟩
  intro o n h j i hi
  have ok := valid_cell o n h j i hi
  have len : (root n j i).marks.length ≤ 2*k+2 := by
    simp only [root,dilate,List.length_map]
    exact planMarks_length _ _
  have hf : sums i 2 ≤ 2*planSize n := by
    unfold sums
    split
    · exact Nat.le_of_lt_succ (Fin.isLt _)
    · exact Nat.zero_le _
  simp only [atCell,cellRun,joint_out]
  apply Nat.add_le_add (g len (root_small n j i) ok)
  have z : planSize n ≤ poolSize k (totalSize n) := (planSize_le n).trans (Nat.le_add_right _ _)
  exact (d ⟨planSize n,j.val,sums i 2,i.1.val,Call.value o (root n j i),
    Nat.le_of_lt_succ j.isLt,hf,Nat.le_of_lt_succ i.1.isLt,ok.output⟩).trans
      (Row.poly_mono hB z)

def chosen (u : Target k) (j : Cycles n) :=
  (u.select (tagsFor n) (indices k) (full (marks n) (planSize n) j.val)).cells

def histogramCost (u : Target k) :=
  ∑ j : Cycles n, ∑ i ∈ chosen n u j, (atCell o n j i).2

theorem histogram_budget (k : ℕ) :
    ∃ P, NatPolynomial P ∧ ∀ (o : ℕ → ℕ) (n : Fin k → ℕ), Accurate o n →
      ∀ u, histogramCost o n u ≤ P (totalSize n) := by
  obtain ⟨P,hP,g⟩ := cell_budget k
  have p := planSize_poly k
  have t := ((cell_poly (2*k+2)).comp p).mul hP
  refine ⟨_,(p.add (.const 1)).mul t,?_⟩
  intro o n h u
  let r := poolSize k (totalSize n)
  have hn : planSize n ≤ r := (planSize_le n).trans (Nat.le_add_right _ _)
  have hc : Fintype.card (HistogramIndex n) ≤ cellBound (2*k+2) r :=
    index_card hn (planMarks_length _ _) (fun x hx =>
      (planMarks_le n x hx).trans (Nat.le_add_left _ _))
  have row (j : Cycles n) (_ : j ∈ univ) :
      (∑ i ∈ chosen n u j, (atCell o n j i).2) ≤ cellBound (2*k+2) r * P (totalSize n) := by
    apply (sum_le_sum (fun i hi => g o n h j i (mem_filter.mp hi).1)).trans
    rw [sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ ((card_le_univ _).trans hc)
  apply (sum_le_sum row).trans
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  exact Nat.mul_le_mul_right _ (Nat.add_le_add_right hn 1)

end GraphCounts.Arithmetic
