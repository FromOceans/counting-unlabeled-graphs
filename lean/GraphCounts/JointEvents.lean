import GraphCounts.BinaryWork

/-! Retain all charged arithmetic events from a joint call. The log is
an accounting list, not an instruction sequence with operand addresses. -/
namespace GraphCounts.Arithmetic
open Mark.Joint Finset

def account (s : Scalar) := (s.val,cost s.log)

def batch {k : ℕ} (f : Fin k → List Event) := (List.finRange k).flatMap f

theorem flat_cost {α : Type} (l : List α) (f : α → List Event) :
    cost (l.flatMap f) = (l.map (fun i => cost (f i))).sum := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [List.flatMap_cons,Scalar.cost_append,ih,List.map_cons,List.sum_cons]

theorem batch_cost {k : ℕ} (f : Fin k → List Event) :
    cost (batch f) = ∑ i, cost (f i) := by
  rw [batch,flat_cost]
  exact (Enumeration.fin k).sum _

def weightEvents (n d : ℕ) (v : Fin (2*d+1) → ℕ) : Scalar :=
  let c := reconstruct (start d) (2*d) (normalized d v)
  let y := dot n id c.1 (2*d+1)
  let z := rescale n d y.1
  let l := batch (fun i => (sampleTrace (query d i) d (v i)).2)
  ⟨z.1,l ++ c.2 ++ y.2 ++ z.2⟩

theorem weight_account (n d : ℕ) (v : Fin (2*d+1) → ℕ) :
    account (weightEvents n d v) = weightRun n d v := by
  simp only [account,weightEvents,weightRun,Scalar.cost_append,batch_cost]

def refineEvents (p : Mark.Plan) (v : Fin (p.B+1) → ℕ) (b h : ℕ) : Scalar :=
  let t := reconstruct p.x p.B (digits p (blocks p v h))
  let z := restoreRun p b h (t.1 b)
  let l := batch (fun i : Fin (p.B+1) => (blockAt p h i (v i)).log)
  ⟨z.val,l ++ t.2 ++ z.log⟩

theorem refine_account (p : Mark.Plan) (v : Fin (p.B+1) → ℕ) (b h : ℕ) :
    account (refineEvents p v b h) = refineRun p v b h := by
  simp only [account,refineEvents,refineRun,Scalar.cost_append,batch_cost,blocks,vector_eq]

def jointEvents (o : ℕ → ℕ) : List ℕ → ℕ → ℕ → (ℕ → ℕ) → (ℕ → ℕ) → Scalar
  | [],n,c,_,_ => weightEvents n (n-c) (fun i => o (query (n-c) i))
  | d::L,n,c,m,f =>
    let p := Mark.Plan.make n c d
    let rows := fun i : Fin (p.B+1) =>
      jointEvents o L (p.N i) (p.C i) m (shift d c (p.C i) f)
    let z := refineEvents p (fun i => (rows i).val) (c-m d) (d*c-f d)
    ⟨z.val,z.log ++ batch (fun i => (rows i).log)⟩

theorem joint_account (o : ℕ → ℕ) (L : List ℕ) (n c : ℕ) (m f : ℕ → ℕ) :
    account (jointEvents o L n c m f) = jointRun o L n c m f := by
  induction L generalizing n c f with
  | nil => exact weight_account _ _ _
  | cons d L ih =>
    rw [jointEvents,jointRun]
    simp only [vector_eq,← ih,← refine_account,account,Scalar.cost_append,batch_cost]

end GraphCounts.Arithmetic
