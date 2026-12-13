import GraphCounts.KernelBuilder

/-! Build the charged tree recursively and share each child between projections. -/
namespace GraphCounts.Builder
open Register Arithmetic Mark.Joint Finset

def build : List ℕ → ℕ → ℕ → (ℕ → ℕ) → (ℕ → ℕ) → Tree ℕ Unit × ℕ
  | [],n,c,_,_ =>
    let w := Code.material fun j : Fin (2*(n-c)+1) => (address (n-c) j).val
    let z := weight n (n-c)
    (z.1.rename (fun i => .slot (w i)),leafFees n c+z.2)
  | d::L,n,c,m,f =>
    let p := Mark.Plan.make n c d
    let rows := Code.material fun i : Fin (p.B+1) =>
      let N := pointN n c d i
      let C := (pointC n c d i).val
      let cache := markCache d c C f L
      let q := build L N.val C m (markRead cache)
      (q.1,(cost N.log + cost (pointC n c d i).log) + (markFee cache + q.2))
    let children := Tree.rows (p.B+1) fun i => (rows i).1
    let z := refineStep p (c-m d) (d*c-f d)
    let a := cost (origin n c d).log + cost (nodeTrace c d p.B (m d) (f d))
    (children.seq z.1,(a+z.2) + ∑ i, (rows i).2)

theorem build_eq (L : List ℕ) (n c : ℕ) (m f : ℕ → ℕ) :
    build L n c m f = (Tree.joint L n c m f,(Formula.build L n c m f).2) := by
  induction L generalizing n c f with
  | nil => simp only [build,Tree.joint,Formula.build,weight_eq]
  | cons d L ih =>
    simp only [build,Tree.joint,Formula.build,Code.material_eq,ih,refine_eq]

variable {α : Type}

def fold (f : α → Tree ℕ Unit × ℕ) : List α → Tree ℕ Unit × ℕ
  | [] => (.ret (fun _ => .lit 0),0)
  | i::l =>
    let x := f i
    let y := fold f l
    (.bin .add x.1 y.1,x.2+y.2)

theorem fold_eq {f : α → Tree ℕ Unit × ℕ} {g : α → Tree ℕ Unit}
    {u : α → Code ℕ Unit × ℕ} (h : ∀ i, f i = (g i,(u i).2)) (l : List α) :
    fold f l = (Tree.fold g l,(Code.buildSum u l).2) := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [fold,Tree.fold,Code.buildSum,h,ih]

end GraphCounts.Builder
