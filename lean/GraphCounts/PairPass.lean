import GraphCounts.LinearKeep

/-! Fanout and binary gates with exact traversal counts. -/
namespace GraphCounts.Register.Pass
open Code Arithmetic
variable {ι κ σ : Type}

def combine (p : Code ι κ) (q : Code ι σ) :=
  let a := carry id p
  let b := route (fun i => Src.slot (Sum.inl (β := κ) i)) q
  let c := carry id b.1
  let d := chain c.1 (.ret
    (Sum.elim (fun i => .slot (.inl (.inr i))) (fun j => .slot (.inr j))))
  let e := chain a.1 d.1
  (e.1,a.2+b.2+c.2+d.2+e.2)

theorem combine_eq (p : Code ι κ) (q : Code ι σ) :
    combine p q = (p.pair q,2*p.gates+4*q.gates+7) := by
  simp only [combine,fast_keep,route_eq,chain_eq,keep_gates,rewire_gates,seq_gates,gates]
  apply Prod.ext
  · rfl
  · dsimp
    omega

def operation (o : Op) (p q : Code ι Unit) :=
  let a := combine p q
  let b := chain a.1 (.gate o (.slot (.inl ())) (.slot (.inr ())) (one (.slot none)))
  (b.1,a.2+b.2)

theorem operation_eq (o : Op) (p q : Code ι Unit) :
    operation o p q = (binary o p q,3*p.gates+5*q.gates+10) := by
  simp only [operation,combine_eq,chain_eq,pair_gates,one,gates,binary,Prod.mk.injEq,true_and]
  omega

end GraphCounts.Register.Pass
