import GraphCounts.ChargedScan

/-! Generate each raw histogram, test every cell and fold the survivors.
The extra charge is the exact sum of the raw predicate fees and list visits. -/
namespace GraphCounts.Builder
open Arithmetic Register Decode Decode.Row Mark.Joint Finset

theorem fold_extra {α : Type} {f g : α → Tree ℕ Unit × ℕ} {c : α → ℕ}
    (h : ∀ i, f i = ((g i).1,(g i).2 + c i)) (l : List α) :
    fold f l = ((fold g l).1,(fold g l).2 + (l.map c).sum) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [fold,h,ih,List.map_cons,List.sum_cons,Prod.mk.injEq,true_and]
    omega

variable {k : ℕ} (n : Fin k → ℕ) (u : Target k)

def scanRow (j : Cycles n) :=
  let b := Enumeration.buildCells (marks n) (planSize n)
  let s := scan (fun i => let z := cellCheck n u j i; (z.ok,z.fee)) b.out.data
  let a := fold (cell n j) s.1
  (a.1,a.2+(b.work+b.out.data.length+s.2))

def rowExtra (j : Cycles n) :=
  let b := Enumeration.buildCells (marks n) (planSize n)
  b.work + b.out.data.length + ∑ i, (cellCheck n u j i).fee

theorem scanRow_eq (j : Cycles n) :
    scanRow n u j = ((row n u j).1,(row n u j).2+rowExtra n u j) := by
  simp only [scanRow,scan_eq,cell_ok,row,Code.selectedList,Enumeration.buildCells_eq,
    rowExtra,Enumeration.sum]

def extra := Enumeration.visits n + filterFee n u + setupFee n

def scanFamily (Z : ℕ) :=
  let a := fold (scanRow n u) (Enumeration.fin (planSize n+1)).data
  let b := Formula.normal n u Z
  (a.1.seq (Tree.expr b),a.2 + b.fee + 2*(planSize n+1) + setupFee n)

theorem scanFamily_eq (Z : ℕ) :
    scanFamily n u Z = ((family n u Z).1,(family n u Z).2+extra n u) := by
  simp only [scanFamily,fold_extra (scanRow_eq n u),family,Enumeration.sum,extra,
    rowExtra,Enumeration.visits,filterFee,sum_add_distrib,sum_const,card_univ,
    Fintype.card_fin,smul_eq_mul,Prod.mk.injEq,true_and]
  ring

end GraphCounts.Builder
