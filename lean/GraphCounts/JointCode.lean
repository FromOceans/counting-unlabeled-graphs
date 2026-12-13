import GraphCounts.RefineCode

/-! A fixed instruction sequence for a joint call. Oracle positions are
input labels. Later rewiring restricts those labels to the supplied prefix. -/
namespace GraphCounts.Register.Code
open Arithmetic Mark.Joint

def jointCode : List ℕ → ℕ → ℕ → (ℕ → ℕ) → (ℕ → ℕ) → Code ℕ Unit
  | [],n,c,_,_ => (weightCode n (n-c)).rewire (fun i => .slot (query (n-c) i))
  | d::L,n,c,m,f =>
    let p := Mark.Plan.make n c d
    let children := tab (p.B+1) fun i =>
      jointCode L (p.N i) (p.C i) m (shift d c (p.C i) f)
    children.seq (refineCode p (c-m d) (d*c-f d))

theorem Computes.rewire {ι κ : Type} {p : Code ι Unit} {v : κ → ℕ} {z : ℕ × ℕ}
    (w : ι → Src κ) (h : p.Computes (fun i => (w i).read v) z) :
    (p.rewire w).Computes v z := by
  constructor
  · rw [out,rewire_run]; exact h.val
  · rw [costAt,rewire_run]; exact h.work

theorem joint_spec (o : ℕ → ℕ) (L : List ℕ) (n c : ℕ) (m f : ℕ → ℕ)
    (ok : Call.Valid o ⟨L,n,c,m,f⟩) :
    (jointCode L n c m f).Computes o (jointRun o L n c m f) := by
  induction L generalizing n c f with
  | nil =>
    rw [jointCode,jointRun]
    apply Computes.rewire
    exact weight_spec n (n-c) (fun i => o (query (n-c) i))
  | cons d L ih =>
    have g := Mark.Plan.good_make (ok.valid d (by simp)).1 ok.cycles
    have hb : c-m d ≤ (Mark.Plan.make n c d).B := (Nat.sub_le _ _).trans g.cB
    simp only [jointCode,jointRun,vector_eq]
    exact refine_rows _ _ _ hb _ _ _ fun i => ih _ _ _ (ok.child_valid i)

theorem compiled_joint (k : ℕ) :
    ∃ P, NatPolynomial P ∧ ∀ {L : List ℕ} {n c r : ℕ} {m f o : ℕ → ℕ},
      L.length ≤ k → Call.Small r ⟨L,n,c,m,f⟩ → Call.Valid o ⟨L,n,c,m,f⟩ →
      let p := jointCode L n c m f
      p.out o = joint n c L m f ∧ p.gates ≤ p.costAt o ∧ p.costAt o ≤ P r := by
  obtain ⟨P,hP,g⟩ := joint_budget k
  refine ⟨P,hP,?_⟩
  intro L n c r m f o hl s ok p
  have h := joint_spec o L n c m f ok
  refine ⟨?_,p.gates_le o,h.work.trans (g hl s ok)⟩
  exact h.val.trans ((joint_out _ _ _ _ _ _).trans
    (solve_correct m f ok.cycles ok.nodup ok.valid o ok.correct))

end GraphCounts.Register.Code
