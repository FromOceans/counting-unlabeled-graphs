import GraphCounts.JointBuilder

/-! Share the charged trees through the histogram and target folds. -/
namespace GraphCounts.Builder
open Register Arithmetic Mark.Joint Decode Decode.Row
variable {k : ℕ} (n : Fin k → ℕ) (u : Target k)

def cell (j : Cycles n) (i : HistogramIndex n) :=
  let r := root n j i
  let q := build r.marks r.n r.c r.m r.f
  let z := Formula.digit (planSize n) j.val (stretchFactor (planSize n)) (sums i 2) i.1.val
  (q.1.seq (Tree.expr z),q.2+z.fee)

theorem cell_eq (j : Cycles n) (i : HistogramIndex n) :
    cell n j i = (Tree.cell n j i,(Formula.buildCell n j i).2) := by
  simp only [cell,build_eq,Tree.cell,Formula.buildCell]

def row (j : Cycles n) := fold (cell n j) (Code.selectedList n u j)

theorem row_eq (j : Cycles n) :
    row n u j = (Tree.fold (Tree.cell n j) (Code.selectedList n u j),
      (Formula.buildRow n u j).2) :=
  fold_eq (u := Formula.buildCell n j) (cell_eq n j) _

def family (Z : ℕ) :=
  let a := fold (row n u) (Enumeration.fin (planSize n+1)).data
  let b := Formula.normal n u Z
  (a.1.seq (Tree.expr b),a.2+b.fee)

theorem family_eq (Z : ℕ) :
    family n u Z = (Tree.family n u Z,(Formula.family n u Z).2) := by
  simp only [family,fold_eq (u := Formula.buildRow n u) (row_eq n u),
    Tree.family,Formula.family,Formula.buildMerge]

def targets (test : (Fin k → ℕ) → Target k → Bool) (r Z : ℕ) :=
  fold (fun b : Accepted test r => family (sizes b.val) (target b.val) Z)
    (Enumeration.accepted test r).data

theorem targets_eq (test : (Fin k → ℕ) → Target k → Bool) (r Z : ℕ) :
    targets test r Z = (Tree.targets test r Z,(Formula.targets test r Z).2) := by
  unfold targets Tree.targets Formula.targets
  apply fold_eq
  intro i
  exact family_eq _ _ _

end GraphCounts.Builder
