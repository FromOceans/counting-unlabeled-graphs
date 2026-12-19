import GraphCounts.WhileBound

/-! Polynomial-time word functions on unary inputs. Different routines
can have different finite workspaces. Their outputs need not be clean. -/
namespace GraphCounts.While
open Multi Binary Mark.Joint

def StackPoly (f : ℕ → Word) :=
  ∃ (I : Type) (_ : Fintype I) (p : Code I Bool) (src : I → Option Bool) (out : I)
    (T : ℕ → ℕ), NatPolynomial T ∧ Realizes p src out f T

theorem StackPoly.tape {f : ℕ → Word} (h : StackPoly f) : TapePoly f := by
  obtain ⟨I,_,p,src,out,T,hT,h⟩ := h
  exact polynomial h hT

namespace Space
variable {I J A : Type}

def join (s : I → A) (t : J → A) : I ⊕ J → A := Sum.elim s t

def left (I J : Type) : Wiring I (I ⊕ J) where
  pick := Sum.inl
  route
    | .inl i => some i
    | .inr _ => none
  left _ := rfl
  right j i e := by cases j <;> simp_all

def right (I J : Type) : Wiring J (I ⊕ J) where
  pick := Sum.inr
  route
    | .inr j => some j
    | .inl _ => none
  left _ := rfl
  right j i e := by cases j <;> simp_all

theorem unary_join (s : I → Option Bool) (t : J → Option Bool) (n : ℕ) :
    unaryData (join s t) n = join (unaryData s n) (unaryData t n) := by
  funext i; cases i <;> rfl

theorem run_left {p : Code I A} {s t : Stacks I A} {n : ℕ}
    (h : Exec p s t n) (r : Stacks J A) :
    Exec ((left I J).lift p) (join s r) (join t r) n := by
  refine Wiring.call _ h rfl ?_
  funext i; cases i <;> rfl

theorem run_right {p : Code J A} {s t : Stacks J A} {n : ℕ}
    (h : Exec p s t n) (r : Stacks I A) :
    Exec ((right I J).lift p) (join r s) (join r t) n := by
  refine Wiring.call _ h rfl ?_
  funext i; cases i <;> rfl

def both (p : Code I A) (q : Code J A) : Code (I ⊕ J) A :=
  .seq ((left I J).lift p) ((right I J).lift q)

theorem both_exec {p : Code I A} {q : Code J A} {s t : Stacks I A} {r u : Stacks J A}
    {n m : ℕ} (a : Exec p s t n) (b : Exec q r u m) :
    Exec (both p q) (join s r) (join t u) (1+n+m) :=
  Exec.seq (run_left a r) (run_right b t)

def inputs (K : Type) (x y : Word) : Stacks (Bool ⊕ K) Bool
  | .inl false => x
  | .inl true => y
  | .inr _ => []

def plug {K : Type} [DecidableEq I] [DecidableEq J] (i : I) (j : J) :
    Wiring (Bool ⊕ K) ((I ⊕ J) ⊕ K) where
  pick
    | .inl false => .inl (.inl i)
    | .inl true => .inl (.inr j)
    | .inr k => .inr k
  route
    | .inl (.inl a) => if a = i then some (.inl false) else none
    | .inl (.inr b) => if b = j then some (.inl true) else none
    | .inr k => some (.inr k)
  left k := by rcases k with (b|k); cases b <;> simp; rfl
  right a b e := by
    rcases a with ((x|y)|z)
    · by_cases h : x = i <;> simp_all; subst b; rfl
    · by_cases h : y = j <;> simp_all; subst b; rfl
    · simp_all; subst b; rfl

end Space
end GraphCounts.While

namespace GraphCounts.While
open Multi Binary Mark.Joint Space

theorem StackPoly.combine {f g h : ℕ → Word} (a : StackPoly f) (b : StackPoly g)
    {K : Type} [Fintype K] (p : Code (Bool ⊕ K) Bool) (o : Bool ⊕ K)
    {T : ℕ → ℕ} (hT : NatPolynomial T)
    (e : ∀ n, ∃ s, Within p (Space.inputs K (f n) (g n)) s (T n) ∧ s o = h n) :
    StackPoly h := by
  classical
  obtain ⟨I,_,u,x,i,U,hU,hu⟩ := a
  obtain ⟨J,_,v,y,j,V,hV,hv⟩ := b
  let w := plug (K := K) i j
  let c := (left (I ⊕ J) K).lift (both u v)
  let src := Space.join (Space.join x y) (fun _ : K => none)
  refine ⟨_,inferInstance,.seq c (w.lift p),src,w.pick o,_,
    ((NatPolynomial.const 1).add (((NatPolynomial.const 1).add hU).add hV)).add hT,?_⟩
  intro n
  obtain ⟨s,m,a,am,hs⟩ := hu n
  obtain ⟨t,l,b,bl,ht⟩ := hv n
  obtain ⟨z,⟨k,d,bk⟩,hz⟩ := e n
  let r := Space.join (Space.join s t) (fun _ : K => ([] : Word))
  have f₁ : Exec c (unaryData src n) r (1+m+l) := by
    unfold src
    rw [unary_join,unary_join]
    exact run_left (both_exec a b) _
  have f₂ : r ∘ w.pick = Space.inputs K (f n) (g n) := by
    funext q
    rcases q with (q|q)
    · cases q
      · exact hs
      · exact ht
    · rfl
  refine ⟨_,_,Exec.seq f₁ (w.call d f₂ rfl),?_,?_⟩
  · dsimp only; omega
  · exact (w.pick_fill r z o).trans hz

end GraphCounts.While
