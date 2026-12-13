import GraphCounts.RegisterPass

/-! Pass the surviving input positions down the program once. This avoids
one traversal of each suffix while preserving the exact output wiring. -/
namespace GraphCounts.Register.Pass
open Code
variable {ι κ σ τ : Type}

theorem post_comp (p : Code ι κ) (f : σ → Src κ) (g : τ → σ) :
    (p.post f).post (fun i => .slot (g i)) = p.post (fun i => f (g i)) := by
  induction p with
  | ret => rfl
  | gate op x y t ih => exact congrArg (Code.gate op x y) (ih f)

theorem post_id (p : Code ι κ) : p.post Src.slot = p := by
  induction p with
  | ret => rfl
  | gate op x y t ih => exact congrArg (Code.gate op x y) ih

def carry {ι κ σ : Type} (f : σ → ι) : Code ι κ → Code ι (σ ⊕ κ) × ℕ
  | .ret w => (.ret (Sum.elim (fun j => .slot (f j)) w),1)
  | .gate op x y t =>
    let z := carry (fun j => some (f j)) t
    (.gate op x y z.1,z.2+1)

def wires (f : σ → ι) : σ ⊕ κ → ι ⊕ κ := Sum.map f id

theorem carry_eq (f : σ → ι) (p : Code ι κ) :
    carry f p = (p.keep.post (fun i => .slot (wires f i)),p.gates+1) := by
  induction p with
  | ret w =>
    simp only [carry,keep,post,seq,rewire,Src.subst]
    congr 2
    funext i
    cases i <;> rfl
  | gate op x y t ih =>
    simp only [carry,ih,keep,gates,Prod.mk.injEq,and_true]
    apply congrArg (Code.gate op x y)
    refine Eq.trans ?_ (post_comp t.keep _ (wires f)).symm
    congr 1
    funext i
    cases i <;> rfl

theorem fast_keep (p : Code ι κ) : carry id p = (p.keep,p.gates+1) := by
  rw [carry_eq]
  have e : (wires (κ := κ) (id : ι → ι)) = id := by
    funext i
    cases i <;> rfl
  rw [e]
  exact congrArg (fun q => (q,p.gates+1)) (post_id _)

end GraphCounts.Register.Pass
