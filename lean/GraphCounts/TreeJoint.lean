import GraphCounts.TreeKernels

/-! The full recursion has a linear-size composition tree even when its
depth varies. This structural estimate needs no valid-oracle hypothesis. -/
namespace GraphCounts.Register.Tree
open Arithmetic

def joint : List ℕ → ℕ → ℕ → (ℕ → ℕ) → (ℕ → ℕ) → Tree ℕ Unit
  | [],n,c,_,_ =>
    let w := Code.material fun j : Fin (2*(n-c)+1) => (address (n-c) j).val
    (weight n (n-c)).rename (fun i => .slot (w i))
  | d::L,n,c,m,f =>
    let p := Mark.Plan.make n c d
    let children := rows (p.B+1) fun i =>
      let N := pointN n c d i
      let C := (pointC n c d i).val
      let cache := markCache d c C f L
      joint L N.val C m (markRead cache)
    children.seq (refineStep p (c-m d) (d*c-f d))

theorem joint_code (L : List ℕ) (n c : ℕ) (m f : ℕ → ℕ) :
    (joint L n c m f).code = Code.jointCode L n c m f := by
  rw [← Code.prepared_code]
  induction L generalizing n c f with
  | nil => simp only [joint,code,weight_code,Code.prepared]
  | cons d L ih =>
    simp only [joint,code,rows_code,ih,refine_code,Code.prepared,Code.material_eq]

theorem joint_size (L : List ℕ) (n c : ℕ) (m f : ℕ → ℕ) :
    (joint L n c m f).nodes+3 ≤ 26*(joint L n c m f).code.gates := by
  induction L generalizing n c f with
  | nil =>
    simp only [joint,nodes,code,Code.rewire_gates]
    exact weight_size _ _
  | cons d L ih =>
    let p := Mark.Plan.make n c d
    let q := fun i : Fin (p.B+1) =>
      let C := (pointC n c d i).val
      joint L (pointN n c d i).val C m (markRead (markCache d c C f L))
    have a := rows_le (a := 26) (f := q) (fun i => ih _ _ _)
    have b := refine_size p (c-m d) (d*c-f d)
    change ((rows _ q).seq (refineStep p (c-m d) (d*c-f d))).nodes+3 ≤
      26*((rows _ q).seq (refineStep p (c-m d) (d*c-f d))).code.gates
    rw [nodes,code,Code.seq_gates]
    omega

end GraphCounts.Register.Tree
