import GraphCounts.GateCounts

/-! Count visits to constructors of register code. Evaluating the source
maps stored at return nodes is a separate operation. -/
namespace GraphCounts.Register.Pass
open Code
variable {ι κ σ : Type}

def route {ι κ σ : Type} (f : ι → Src σ) : Code ι κ → Code σ κ × ℕ
  | .ret w => (.ret (fun j => (w j).subst f),1)
  | .gate op x y t =>
    let q := route (lift f) t
    (.gate op (x.subst f) (y.subst f) q.1,q.2+1)

theorem route_eq (f : ι → Src σ) (p : Code ι κ) :
    route f p = (p.rewire f,p.gates+1) := by
  induction p generalizing σ with
  | ret => rfl
  | gate op x y t ih => simp only [route,ih,rewire,gates]

def chain {ι κ σ : Type} : Code ι κ → Code κ σ → Code ι σ × ℕ
  | .ret w,q =>
    let z := route w q
    (z.1,z.2+1)
  | .gate op x y t,q =>
    let z := chain t q
    (.gate op x y z.1,z.2+1)

theorem chain_eq (p : Code ι κ) (q : Code κ σ) :
    chain p q = (p.seq q,p.gates+q.gates+2) := by
  induction p with
  | ret => simp only [chain,route_eq,seq,gates,zero_add]
  | gate op x y t ih =>
    simp only [chain,ih,seq,gates,Prod.mk.injEq,true_and]
    omega

def retain {ι κ : Type} : Code ι κ → Code ι (ι ⊕ κ) × ℕ
  | .ret w => (.ret (Sum.elim Src.slot w),1)
  | .gate op x y t =>
    let a := retain t
    let w := Sum.elim (fun i => Src.slot (.inl (some i))) (fun j => .slot (.inr j))
    let z := chain a.1 (.ret w)
    (.gate op x y z.1,a.2+z.2+1)

theorem retain_code (p : Code ι κ) : (retain p).1 = p.keep := by
  induction p with
  | ret => rfl
  | gate op x y t ih => simp only [retain,chain_eq,ih,keep,post]

theorem retain_visits (p : Code ι κ) :
    2*(retain p).2 = p.gates*p.gates + 5*p.gates + 2 := by
  induction p with
  | ret => rfl
  | gate op x y t ih =>
    simp only [retain,chain_eq,retain_code,keep_gates,gates]
    nlinarith

end GraphCounts.Register.Pass
