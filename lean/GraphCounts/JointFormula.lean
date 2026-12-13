import GraphCounts.KernelFormula

/-! A single joint builder combining cached preparation and literal charges. -/
namespace GraphCounts.Register.Formula
open Arithmetic Mark.Joint Finset

def build : List ℕ → ℕ → ℕ → (ℕ → ℕ) → (ℕ → ℕ) → Code ℕ Unit × ℕ
  | [],n,c,_,_ =>
    let w := Code.material fun j : Fin (2*(n-c)+1) => (address (n-c) j).val
    let z := weight n (n-c)
    (z.1.rewire (fun i => .slot (w i)),leafFees n c+z.2)
  | d::L,n,c,m,f =>
    let p := Mark.Plan.make n c d
    let rows := Code.material fun i : Fin (p.B+1) =>
      let N := pointN n c d i
      let C := (pointC n c d i).val
      let cache := markCache d c C f L
      let q := build L N.val C m (markRead cache)
      (q.1,(cost N.log + cost (pointC n c d i).log) + (markFee cache + q.2))
    let children := Code.tab (p.B+1) fun i => (rows i).1
    let z := refineStep p (c-m d) (d*c-f d)
    let a := cost (origin n c d).log + cost (nodeTrace c d p.B (m d) (f d))
    (children.seq z.1,(a+z.2) + ∑ i, (rows i).2)

theorem build_code (L : List ℕ) (n c : ℕ) (m f : ℕ → ℕ) :
    (build L n c m f).1 = Code.jointCode L n c m f := by
  rw [← Code.prepared_code]
  induction L generalizing n c f with
  | nil => simp only [build,Code.prepared,weight_code]
  | cons d L ih =>
    simp only [build,Code.prepared,Code.material_eq,ih,refine_code]

theorem build_fee (o : ℕ → ℕ) (L : List ℕ) (n c : ℕ) (m f g : ℕ → ℕ)
    (ok : Call.Valid o ⟨L,n,c,m,g⟩) (eq : ∀ e ∈ L, f e = g e) :
    (build L n c m f).2 ≤ (Code.prepared L n c m f).2 + (jointRun o L n c m g).2 := by
  induction L generalizing n c f g with
  | nil =>
    simp only [build,Code.prepared,jointRun]
    exact Nat.add_le_add le_rfl (weight_fee _ _ _)
  | cons d L ih =>
    let p := Mark.Plan.make n c d
    obtain ⟨a,t⟩ := List.forall_mem_cons.mp eq
    have good : p.Good := Mark.Plan.good_make (ok.valid d (by simp)).1 ok.cycles
    have hb : c-m d ≤ p.B := (Nat.sub_le _ _).trans good.cB
    simp only [build,Code.prepared,jointRun,Code.material_eq,vector_eq,pointC_val,pointN_val,a]
    rw [add_add_add_comm _ (∑ _ : Fin (p.B+1), _) _ _,← sum_add_distrib]
    apply Nat.add_le_add (Nat.add_le_add le_rfl (refine_fee _ _ _ _ hb))
    apply sum_le_sum
    intro i _
    have lift {x y z a b : ℕ} (h : x ≤ y+z) : a+(b+x) ≤ (a+(b+y))+z := by omega
    apply lift
    apply ih _ _ _ _ (ok.child_valid i)
    intro e he
    rw [markRead_eq he]
    simp only [shift,t e he]

end GraphCounts.Register.Formula
