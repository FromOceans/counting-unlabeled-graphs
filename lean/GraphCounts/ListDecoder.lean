import GraphCounts.ScanLists

/-! Explicit outer loops for the finite decoder. Neither the histogram
scan nor the box scan constructs a finite set of accepted candidates. -/
namespace GraphCounts.Enumeration
open Decode Decode.Row Mark.Joint Finset
variable {k : ℕ} (o : ℕ → ℕ) (n : Fin k → ℕ) (u : Target k)

def keep (j : Cycles n) (i : HistogramIndex n) : Bool :=
  decide (sums i 1 = j.val ∧ ∀ d ∈ marks n, 0 < d ∧
    multiplicities i d ≤ j.val ∧ sums i d ≤ d*j.val) &&
  decide (u.accepts (tagsFor n) (indices k) j.val i.1.val (multiplicities i) (sums i))

theorem keep_iff (j : Cycles n) (i : HistogramIndex n) :
    keep n u j i = true ↔ i ∈ Arithmetic.chosen n u j := by
  simp only [keep,Bool.and_eq_true,decide_eq_true_eq,Arithmetic.chosen,Target.select,
    full,mem_filter,mem_univ,true_and]

def scanRow (j : Cycles n) :=
  ((cells (marks n) (planSize n)).data.map fun i =>
    if keep n u j i then
      directDigit o (planSize n) j.val (stretchFactor (planSize n)) (marks n)
        (multiplicities i) (sums i) i.1.val
    else 0).sum

theorem scanRow_eq (j : Cycles n) :
    scanRow o n u j = ∑ i ∈ Arithmetic.chosen n u j,
      directDigit o (planSize n) j.val (stretchFactor (planSize n)) (marks n)
        (multiplicities i) (sums i) i.1.val := by
  rw [scanRow,sum,← Finset.sum_filter]
  congr 1
  ext i
  simp only [mem_filter,mem_univ,true_and,keep_iff]

def merge := ((fin (planSize n+1)).data.map (scanRow o n u)).sum

theorem merge_eq : merge o n u = directMerged o n u := by
  rw [merge,sum]
  simp only [scanRow_eq]
  rfl

def family (Z : ℕ) :=
  merge o n u * normalization (tagsFor n) n u.cycles (indices k) /
    (planSize n).factorial * Z / vertexFactor n

theorem family_eq (Z : ℕ) : family o n u Z = directFamilies o n u Z := by
  rw [family,merge_eq,directFamilies]

def scan {c t : ℕ} (P : StaticPlan c t 6) (n q d : ℕ) :=
  let r := Tables.groupBudget (d+1) 6
  let Z := P.factor d
  ((boxes (c+(6+6)) r).data.map
    (scanEntry r (P.test n q d) (fun s u => family o s u Z))).sum / (d+1).factorial^6

theorem scan_eq {c t : ℕ} (P : StaticPlan c t 6) (n q d : ℕ) :
    scan o P n q d = P.run n q d o := by
  simp only [scan,sum,family_eq,StaticPlan.run]

end GraphCounts.Enumeration

namespace GraphCounts.FiniteDecoder

def runLists (P : FiniteDecoder) (n : ℕ) (v : Array ℕ) :=
  Enumeration.scan (read (P.width.eval n) v) P.plan n (P.length.eval n) (P.steps.eval n)

theorem runLists_eq (P : FiniteDecoder) (n : ℕ) (v : Array ℕ) :
    P.runLists n v = P.run n v := Enumeration.scan_eq _ _ _ _ _

end GraphCounts.FiniteDecoder
