import GraphCounts.TreeJoint

/-! Both histogram folds and the outer target sum preserve a common
linear bound on the number of construction nodes. -/
namespace GraphCounts.Register.Tree
open Arithmetic Decode Decode.Row Mark.Joint
variable {ι κ α : Type}

def Compact (t : Tree ι κ) := t.nodes ≤ 26*t.code.gates+1

def fold (f : α → Tree ι Unit) : List α → Tree ι Unit
  | [] => .ret (fun _ => .lit 0)
  | a::l => .bin .add (f a) (fold f l)

theorem fold_code (f : α → Tree ι Unit) (l : List α) :
    (fold f l).code = Code.foldCode (fun x => (f x).code) l := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [fold,code,Code.foldCode,ih]

theorem fold_size {f : α → Tree ι Unit} (h : ∀ i, Compact (f i)) (l : List α) :
    Compact (fold f l) := by
  induction l with
  | nil => exact le_rfl
  | cons x l ih =>
    have a := h x
    unfold Compact at a ih ⊢
    rw [fold,nodes,code,Code.binary_gates]
    omega

theorem Compact.after {p : Tree ι κ} (h : Compact p) {e : Formula κ} (he : 1 ≤ e.emit.gates) :
    Compact (p.seq (expr e)) := by
  unfold Compact at *
  rw [nodes,code,Code.seq_gates,expr_size,expr_code]
  omega

variable {k : ℕ} (n : Fin k → ℕ) (u : Target k) (Z : ℕ)

def cell (j : Cycles n) (i : HistogramIndex n) :=
  let r := root n j i
  (joint r.marks r.n r.c r.m r.f).seq
    (expr (Formula.digit (planSize n) j.val (stretchFactor (planSize n)) (sums i 2) i.1.val))

theorem cell_size (j : Cycles n) (i : HistogramIndex n) : Compact (cell n j i) := by
  let r := root n j i
  have h := joint_size r.marks r.n r.c r.m r.f
  unfold cell Compact
  simp only [nodes,code,Code.seq_gates,expr_size]
  unfold r at h
  omega

def family :=
  let row := fun j => fold (cell n j) (Code.selectedList n u j)
  let a := fold row (Enumeration.fin (planSize n+1)).data
  a.seq (expr (Formula.normal n u Z))

theorem family_code : (family n u Z).code = Code.familyCode n u Z := by
  simp only [family,code,fold_code,cell,joint_code,expr_code,Formula.digit_code,
    Formula.normal_code]
  rfl

theorem family_size : Compact (family n u Z) := by
  apply Compact.after (fold_size (fun j => fold_size (cell_size n j) _) _)
  rw [Formula.normal_code,Code.normalizeCode,Code.binary_gates]
  omega

def targets (test : (Fin k → ℕ) → Target k → Bool) (r Z : ℕ) :=
  fold (fun b : Accepted test r => family (sizes b.val) (target b.val) Z)
    (Enumeration.accepted test r).data

theorem targets_code (test : (Fin k → ℕ) → Target k → Bool) (r Z : ℕ) :
    (targets test r Z).code = Code.targetsCode test r Z := by
  simp only [targets,fold_code,family_code,Code.targetsCode]

theorem targets_size (test : (Fin k → ℕ) → Target k → Bool) (r Z : ℕ) :
    Compact (targets test r Z) := fold_size (fun _ => family_size _ _ _) _

end GraphCounts.Register.Tree
