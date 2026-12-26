import GraphCounts.UnaryBitComplete

/-! Simultaneous substitution of two computed words. The program
can request either word on any fixed number of input stacks. -/
namespace GraphCounts.While
open Multi Binary Call Mark.Joint
namespace Two
variable {I : Type}

def data (s : I → Option Bool) (a b : Word) : Stacks I Bool := fun i =>
  match s i with
  | none => []
  | some false => a
  | some true => b

def copy (s : I → Option Bool) : Act (Port I) Bool := fun v j =>
  match j with
  | .inl _ => .pop
  | .inr i => match s i with
    | none => .idle
    | some b => Row.save (v (.inl b))

def live : Test (Port I) Bool := fun v =>
  (v (.inl false)).isSome || (v (.inl true)).isSome

def setup (s : I → Option Bool) : Prog I := .loop live (.act (copy s))

theorem one (s : I → Option Bool) (x y a b : Word) :
    Exec (.act (copy s)) (frame x y (data s a b))
      (frame x.tail y.tail (data s (Row.pile x a) (Row.pile y b))) 1 := by
  convert Exec.act (copy s) (frame x y (data s a b)) using 1
  funext j
  rcases j with (k|i)
  · cases k <;> rfl
  · simp only [frame,data,update,copy]
    rcases s i with _|(_|_) <;> rfl

theorem all (s : I → Option Bool) (r : ℕ) (x y a b : Word)
    (u : x.length ≤ r) (v : y.length ≤ r) :
    Within (setup s) (frame x y (data s a b))
      (frame [] [] (data s (x.reverse ++ a) (y.reverse ++ b))) (2*r+1) := by
  induction r generalizing x y a b with
  | zero =>
    have hx := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero u)
    have hy := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero v)
    subst x y
    exact (Exec.stop rfl).within
  | succ r ih =>
    by_cases h : x = [] ∧ y = []
    · obtain ⟨rfl,rfl⟩ := h
      exact (Exec.stop rfl).within.weaken (by omega)
    have e : live (column (frame x y (data s a b)) 0) = true := by
      cases x <;> cases y <;> first | rfl | exact False.elim (h ⟨rfl,rfl⟩)
    have t := ih x.tail y.tail (Row.pile x a) (Row.pile y b)
      (by rw [List.length_tail]; omega) (by rw [List.length_tail]; omega)
    rw [Row.pile_tail,Row.pile_tail] at t
    exact (Within.more e (one _ _ _ _ _).within t).weaken (by omega)

theorem init (s : I → Option Bool) (x y : Word) :
    Within (setup s) (Space.inputs I x.reverse y.reverse)
      (frame [] [] (data s x y)) (2*(x.length+y.length)+1) := by
  have h := all s (x.length+y.length) x.reverse y.reverse [] []
    (by simp) (by simp)
  have e : frame x.reverse y.reverse (data s [] []) = Space.inputs I x.reverse y.reverse := by
    funext j
    rcases j with (k|i)
    · cases k <;> rfl
    · simp only [frame,data,Space.inputs]
      rcases s i with _|(_|_) <;> rfl
  simpa only [e,List.reverse_reverse,List.append_nil] using h

end Two
namespace Params
variable {X Y : Type} {C : Params X} {D : Params Y}

theorem two_inputs {u : X → Y} {x y : X → Word} (a : C.Easy x) (b : C.Easy y)
    (v : D.Var → Bool) (args : ∀ z i, D.arg (u z) i = if v i then y z else x z)
    (size : C.Bound (fun z => D.size (u z))) : Preserves D C u := by
  intro f h
  obtain ⟨I,_,p,src,o,T,hT,e⟩ := h
  obtain ⟨r,hr,ar⟩ := a.length
  obtain ⟨l,hl,bl⟩ := b.length
  obtain ⟨k,hk,ck⟩ := size
  let s := fun i => (src i).map v
  apply a.reverse.combine b.reverse (.seq (Two.setup s) ((Space.right Bool I).lift p))
    (.inr o) ((NatPolynomial.const 1).add
      (((NatPolynomial.const 2).mul (hr.add hl)).add (.const 1)) |>.add (hT.comp hk))
  intro z
  obtain ⟨t,⟨j,g,jb⟩,w⟩ := e (u z)
  have eq : D.initial src (u z) = Two.data s (x z) (y z) := by
    funext i
    simp only [initial,Two.data,s]
    cases src i with
    | none => rfl
    | some i => simp only [get,args,Option.map_some]; cases v i <;> rfl
  rw [eq] at g
  have q := (Two.init s (x z) (y z)).seq (Call.run g [] []).within
  refine ⟨_,q.weaken ?_,w⟩
  have m := jb.trans (Decode.Row.poly_mono hT (ck z))
  exact Nat.add_le_add (Nat.add_le_add_left
    (Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.add_le_add (ar z) (bl z))) le_rfl) _) m

end Params
end GraphCounts.While
