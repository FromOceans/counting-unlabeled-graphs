import GraphCounts.FlatProfile

/-! Compute a tree and its static arithmetic charge together. The tree
is consumed by the direct compiler and the charge matches the numerical
literal builder exactly. -/
namespace GraphCounts.Builder
open Register

def newton (x : ℕ) : (d : ℕ) → Tree (Fin (d+1)) (Fin (d+1)) × ℕ
  | 0 => (.ret Src.slot,0)
  | d+1 =>
    let l := newton x d
    let h := Formula.headRow x (d+1)
    let b := (Tree.expr h).keep.post
      (Fin.cases (.slot (.inr ())) (fun i => .slot (.inl (.inr i))))
    (((Tree.forward (d+1)).seq l.1).keep.seq b,l.2+h.fee)

theorem newton_eq (x d : ℕ) :
    newton x d = (Tree.newton x d,(Formula.newton x d).2) := by
  induction d with
  | zero => rfl
  | succ d ih => simp only [newton,ih,Tree.newton,Tree.back,Formula.newton]

def weight (n d : ℕ) :=
  let s := Code.material fun i : Fin (2*d+1) => Formula.sample (query d i) d i
  let a := Tree.rows (2*d+1) fun i => Tree.expr (s i)
  let b := newton (start d) (2*d)
  let c := Formula.linear n id (id : Fin (2*d+1) → _) (2*d+1)
  let z := Formula.scale n d
  (((a.seq b.1).seq (Tree.expr c)).seq (Tree.expr z),(∑ i, (s i).fee) + b.2 + c.fee + z.fee)

theorem weight_eq (n d : ℕ) : weight n d = (Tree.weight n d,(Formula.weight n d).2) := by
  simp only [weight,Code.material_eq,newton_eq,Tree.weight,Tree.samples,Formula.weight]

def refineStep (p : Mark.Plan) (b h : ℕ) :=
  let s := Code.material (Formula.block p h)
  let a := Tree.rows (p.B+1) fun i => Tree.expr (s i)
  let t := newton p.x p.B
  let z := Formula.restore p b h
  ((a.seq t.1).seq (Tree.expr z),(∑ i, (s i).fee) + t.2 + z.fee)

theorem refine_eq (p : Mark.Plan) (b h : ℕ) :
    refineStep p b h = (Tree.refineStep p b h,(Formula.refineStep p b h).2) := by
  simp only [refineStep,Code.material_eq,newton_eq,Tree.refineStep,Tree.blocks,Formula.refineStep]

end GraphCounts.Builder
