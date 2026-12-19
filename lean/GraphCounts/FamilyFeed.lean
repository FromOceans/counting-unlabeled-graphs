import GraphCounts.FamilyCombine

/-! Substitute a computed word into one port of a second program. Its
other inputs are selected directly from the same parameter context. -/
namespace GraphCounts.While
open Binary Multi Mark.Joint

namespace Space
variable {I K : Type} [DecidableEq I] [DecidableEq K]

def connect (i : I) (k : K) : Wiring K (I ⊕ K) where
  pick j := if j = k then .inl i else .inr j
  route
    | .inl a => if a = i then some k else none
    | .inr b => if b = k then none else some b
  left j := by by_cases h : j = k <;> simp [h]
  right j b e := by
    rcases j with (a|a)
    · by_cases h : a = i <;> simp_all
    · by_cases h : a = k <;> simp_all

end Space

namespace Params
variable {X K : Type} {C : Params X} [Fintype K]

theorem Easy.feed {f g : X → Word} (a : C.Easy f) (p : Code K Bool)
    (src : K → Option C.Var) (k o : K) (v : X → Stacks K Bool)
    (at_k : ∀ x, v x k = f x) (off : ∀ x j, j ≠ k → v x j = C.initial src x j)
    {T : ℕ → ℕ} (ht : NatPolynomial T)
    (h : ∀ x, ∃ s, Within p (v x) s (T (C.size x)) ∧ s o = g x) :
    C.Easy g := by
  classical
  obtain ⟨I,_,q,u,i,U,hu,e⟩ := a
  let w := Space.connect i k
  refine ⟨I ⊕ K,inferInstance,.seq ((Space.left I K).lift q) (w.lift p),
    Space.join u src,w.pick o,_,((NatPolynomial.const 1).add hu).add ht,?_⟩
  intro x
  obtain ⟨s,⟨m,b,bm⟩,bs⟩ := e x
  obtain ⟨t,⟨n,d,dn⟩,dt⟩ := h x
  let z := Space.join s (C.initial src x)
  have eq : z ∘ w.pick = v x := by
    funext j
    by_cases hj : j = k
    · subst j
      simp [w,Space.connect,z,Space.join,bs,at_k]
    · simp [w,Space.connect,z,Space.join,hj,off x j hj]
  have init : C.initial (Space.join u src) x =
      Space.join (C.initial u x) (C.initial src x) := by
    funext j; cases j <;> rfl
  rw [init]
  refine ⟨_,⟨_,Exec.seq (Space.run_left b (C.initial src x)) (w.call d eq rfl),?_⟩,?_⟩
  · dsimp only; omega
  · exact (w.pick_fill z t o).trans dt

end Params
end GraphCounts.While
