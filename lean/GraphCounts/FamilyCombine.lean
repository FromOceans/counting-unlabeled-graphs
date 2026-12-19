import GraphCounts.WordFamily

/-! Assemble word expressions from independent subprograms, reusing
their output stacks as the two input ports of a fixed operation. -/
namespace GraphCounts.While.Params
open Multi Binary Mark.Joint Space Call
variable {X : Type} {C : Params X}

theorem Easy.combine {f g h : X → Word} (a : C.Easy f) (b : C.Easy g)
    {K : Type} [Fintype K] (p : Code (Bool ⊕ K) Bool) (o : Bool ⊕ K)
    {T : ℕ → ℕ} (hT : NatPolynomial T)
    (e : ∀ x, ∃ s, Within p (Space.inputs K (f x) (g x)) s (T (C.size x)) ∧ s o = h x) :
    C.Easy h := by
  classical
  obtain ⟨I,_,u,x,i,U,hU,hu⟩ := a
  obtain ⟨J,_,v,y,j,V,hV,hv⟩ := b
  let w := plug (K := K) i j
  let c := (left (I ⊕ J) K).lift (both u v)
  let src := Space.join (Space.join x y) (fun _ : K => none)
  refine ⟨_,inferInstance,.seq c (w.lift p),src,w.pick o,_,
    ((NatPolynomial.const 1).add (((NatPolynomial.const 1).add hU).add hV)).add hT,?_⟩
  intro z
  obtain ⟨s,⟨m,a,am⟩,hs⟩ := hu z
  obtain ⟨t,⟨l,b,bl⟩,ht⟩ := hv z
  obtain ⟨v',⟨k,d,bk⟩,hz⟩ := e z
  let r := Space.join (Space.join s t) (fun _ : K => ([] : Word))
  have f₁ : Exec c (C.initial src z) r (1+m+l) := by
    have eq : C.initial src z = Space.join (Space.join (C.initial x z) (C.initial y z))
        (blank K) := by
      funext q; rcases q with ((q|q)|q) <;> rfl
    rw [eq]
    exact run_left (both_exec a b) _
  have f₂ : r ∘ w.pick = Space.inputs K (f z) (g z) := by
    funext q
    rcases q with (q|q)
    · cases q
      · exact hs
      · exact ht
    · rfl
  refine ⟨_,⟨_,Exec.seq f₁ (w.call d f₂ rfl),?_⟩,?_⟩
  · dsimp only; omega
  · exact (w.pick_fill r v' o).trans hz

theorem Easy.revAppend {f g : X → Word} (a : C.Easy f) (b : C.Easy g) :
    C.Easy (fun x => (f x).reverse ++ g x) := by
  obtain ⟨r,hr,e⟩ := a.length
  let w := Move.pair (Sum.inl false : Bool ⊕ Unit) (.inl true) (by decide)
  apply a.combine b (w.lift (Move.move false)) (.inl true)
    (((NatPolynomial.const 2).mul hr).add (.const 1))
  intro x
  have h : Exec (w.lift (Move.move false)) (Space.inputs Unit (f x) (g x))
      (Space.inputs Unit [] ((f x).reverse ++ g x)) (2*(f x).length+1) := by
    refine w.call (Move.reverse_exec (f x) (g x)) ?_ ?_
    · funext i; cases i <;> rfl
    · funext i; rcases i with (i|i)
      · cases i <;> rfl
      · rfl
  exact ⟨_,h.within.weaken (Nat.add_le_add (Nat.mul_le_mul_left 2 (e x)) le_rfl),rfl⟩

theorem Easy.reverse {f : X → Word} (a : C.Easy f) : C.Easy (fun x => (f x).reverse) := by
  simpa only [List.append_nil] using a.revAppend (const C [])

theorem Easy.append {f g : X → Word} (a : C.Easy f) (b : C.Easy g) :
    C.Easy (fun x => f x ++ g x) := by
  simpa only [List.reverse_reverse] using a.reverse.revAppend b

theorem Small.add {f g : X → ℕ} (a : C.Small f) (b : C.Small g) :
    C.Small (fun x => f x+g x) := by
  simpa only [Small,unary,List.replicate_add] using Easy.append a b

theorem Small.mul {f g : X → ℕ} (a : C.Small f) (b : C.Small g) :
    C.Small (fun x => f x*g x) := by
  obtain ⟨r,hr,u⟩ := a.bound
  obtain ⟨s,hs,v⟩ := b.bound
  apply Easy.combine a b Counter.multiply (.inr true)
    ((hr.mul (((NatPolynomial.const 4).mul hs).add (.const 6))).add (.const 1))
  intro x
  have e : Space.inputs Bool (unary (f x)) (unary (g x)) = Counter.state (f x) (g x) 0 0 := by
    funext i; rcases i with (i|i) <;> cases i <;> rfl
  have h := Counter.multiply_exec (f x) (g x) 0
  rw [zero_add] at h
  rw [e]
  exact ⟨_,h.within.weaken (Nat.add_le_add
    (Nat.mul_le_mul (u x) (Nat.add_le_add (Nat.mul_le_mul_left _ (v x)) le_rfl)) le_rfl),rfl⟩

end GraphCounts.While.Params
