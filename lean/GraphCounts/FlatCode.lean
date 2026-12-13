import GraphCounts.TreeProfile

/-! Give every new register a permanent number. Instructions accumulate in
reverse order, so appending a gate requires a single list constructor. -/
namespace GraphCounts.Flat
open Register Arithmetic
variable {ι κ σ : Type}

inductive Ref where
  | imm (n : ℕ)
  | original (i : ℕ)
  | result (i : ℕ)

structure Line where
  op : Op
  x : Ref
  y : Ref

structure State where
  count : ℕ
  lines : List Line

def empty : State := ⟨0,[]⟩
def push (s : State) (o : Op) (x y : Ref) : State :=
  ⟨s.count+1,⟨o,x,y⟩::s.lines⟩

def resolve (v : ι → Ref) : Src ι → Ref
  | .lit n => .imm n
  | .slot i => v i

def mapSrc (v : ι → Ref) (w : κ → Src ι) := fun i => resolve v (w i)

def flatten {ι κ : Type} : Code ι κ → State → (ι → Ref) → State × (κ → Ref)
  | .ret w,s,v => (s,mapSrc v w)
  | .gate op a b t,s,v =>
    flatten t (push s op (resolve v a) (resolve v b)) (extend v (.result s.count))

theorem resolve_subst (v : σ → Ref) (w : ι → Src σ) (x : Src ι) :
    resolve v (x.subst w) = resolve (mapSrc v w) x := by cases x <;> rfl

theorem map_lift (v : σ → Ref) (w : ι → Src σ) (a : Ref) :
    mapSrc (extend v a) (lift w) = extend (mapSrc v w) a := by
  funext i
  cases i with
  | none => rfl
  | some j =>
    simp only [mapSrc,lift,extend]
    cases w j <;> rfl

theorem route (p : Code ι κ) (w : ι → Src σ) (s : State) (v : σ → Ref) :
    flatten (p.rewire w) s v = flatten p s (mapSrc v w) := by
  induction p generalizing s σ with
  | ret f =>
    simp only [Code.rewire,flatten,Prod.mk.injEq,true_and]
    funext i
    exact resolve_subst v w (f i)
  | gate op a b t ih =>
    simp only [Code.rewire,flatten,ih,map_lift,resolve_subst]

theorem chain (p : Code ι κ) (q : Code κ σ) (s : State) (v : ι → Ref) :
    flatten (p.seq q) s v = flatten q (flatten p s v).1 (flatten p s v).2 := by
  induction p generalizing s with
  | ret => simp only [Code.seq,flatten,route]
  | gate op a b t ih => simp only [Code.seq,flatten,ih]

theorem post (p : Code ι κ) (f : σ → Src κ) (s : State) (v : ι → Ref) :
    flatten (p.post f) s v = ((flatten p s v).1,mapSrc (flatten p s v).2 f) := by
  rw [Code.post,chain,flatten]

theorem count (p : Code ι κ) (s : State) (v : ι → Ref) :
    (flatten p s v).1.count = s.count+p.gates := by
  induction p generalizing s with
  | ret => rfl
  | gate op a b t ih =>
    rw [flatten,ih,Code.gates]
    simp only [push]
    omega

end GraphCounts.Flat
