import GraphCounts.FlatCode

/-! Direct compilation of shared inputs and arithmetic operations. -/
namespace GraphCounts.Flat
open Register Arithmetic
variable {ι κ σ : Type}

theorem keep (p : Code ι κ) (s : State) (v : ι → Ref) :
    flatten p.keep s v = ((flatten p s v).1,Sum.elim v (flatten p s v).2) := by
  induction p generalizing s with
  | ret w =>
    simp only [Code.keep,flatten,Prod.mk.injEq,true_and]
    funext i
    cases i <;> rfl
  | gate op a b t ih =>
    simp only [Code.keep,flatten,post,ih,Prod.mk.injEq,true_and]
    funext i
    cases i <;> rfl

theorem pair (p : Code ι κ) (q : Code ι σ) (s : State) (v : ι → Ref) :
    flatten (p.pair q) s v =
      let a := flatten p s v
      let b := flatten q a.1 v
      (b.1,Sum.elim a.2 b.2) := by
  simp only [Code.pair,chain,keep,post,route]
  apply Prod.ext
  · rfl
  · funext i
    cases i <;> rfl

theorem binary (op : Op) (p q : Code ι Unit) (s : State) (v : ι → Ref) :
    flatten (Code.binary op p q) s v =
      let a := flatten p s v
      let b := flatten q a.1 v
      (push b.1 op (a.2 ()) (b.2 ()),fun _ => Ref.result b.1.count) := by
  rw [Code.binary,chain,pair]
  rfl

end GraphCounts.Flat
