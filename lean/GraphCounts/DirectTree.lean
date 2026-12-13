import GraphCounts.FlatPair

/-! Traverse a construction tree once. The counter includes the length
of every source lookup chain used by an arithmetic instruction. -/
namespace GraphCounts.Flat
open Register
variable {ι κ : Type}

structure Link where
  ref : Ref
  depth : ℕ

def tick (x : Link) : Link := ⟨x.ref,x.depth+1⟩

def follow (v : ι → Link) : Src ι → Link
  | .lit n => ⟨.imm n,1⟩
  | .slot i => tick (v i)

def join (u : ι → Link) (v : κ → Link) : ι ⊕ κ → Link :=
  Sum.elim (fun i => tick (u i)) (fun j => tick (v j))

structure Output (κ : Type) where
  state : State
  env : κ → Link
  visits : ℕ

def direct {ι κ : Type} : Tree ι κ → State → (ι → Link) → Output κ
  | .ret w,s,v => ⟨s,fun i => follow v (w i),1⟩
  | .rename w p,s,v =>
    let a := direct p s (fun i => follow v (w i))
    ⟨a.state,a.env,a.visits+1⟩
  | .keep p,s,v =>
    let a := direct p s v
    ⟨a.state,join v a.env,a.visits+1⟩
  | .seq p q,s,v =>
    let a := direct p s v
    let b := direct q a.state a.env
    ⟨b.state,b.env,a.visits+b.visits+1⟩
  | .pair p q,s,v =>
    let a := direct p s v
    let b := direct q a.state v
    ⟨b.state,join a.env b.env,a.visits+b.visits+1⟩
  | .bin op p q,s,v =>
    let a := direct p s v
    let b := direct q a.state v
    let x := a.env ()
    let y := b.env ()
    ⟨push b.state op x.ref y.ref,fun _ => ⟨.result b.state.count,1⟩,
      a.visits+b.visits+1+x.depth+y.depth⟩

def refs (v : ι → Link) := fun i => (v i).ref

theorem follow_eq (v : ι → Link) (w : κ → Src ι) :
    refs (fun i => follow v (w i)) = mapSrc (refs v) w := by
  funext i
  change (follow v (w i)).ref = resolve (refs v) (w i)
  cases w i <;> rfl

theorem join_eq (u : ι → Link) (v : κ → Link) :
    refs (join u v) = Sum.elim (refs u) (refs v) := by
  funext i
  cases i <;> rfl

theorem direct_eq (t : Tree ι κ) (s : State) (v : ι → Link) :
    flatten t.code s (refs v) = ((direct t s v).state,refs (direct t s v).env) := by
  induction t generalizing s with
  | ret => simp only [Tree.code,flatten,direct,follow_eq]
  | rename w p ih => rw [Tree.code,route,← follow_eq,ih]; rfl
  | keep p ih => simp only [Tree.code,keep,ih,direct,join_eq]
  | seq p q a b => simp only [Tree.code,chain,a,b,direct]
  | pair p q a b => simp only [Tree.code,pair,a,b,direct,join_eq]
  | bin op p q a b =>
    rw [Tree.code,binary,a]
    dsimp only
    rw [b]
    rfl

end GraphCounts.Flat
