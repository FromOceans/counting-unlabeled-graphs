import GraphCounts.FamilyLoop
import GraphCounts.FamilyFeed

/-! Extend a parameter context by one bounded index. Input selection
splits into fixed outer registers and a broadcast of the index. -/
namespace GraphCounts.While.Params
open Multi Binary Mark.Joint Call
variable {X I : Type} {C : Params X} {n : X → ℕ}

abbrev Index (n : X → ℕ) := (x : X) × Fin (n x)

noncomputable def extend (a : C.Small n) : Params (Index n) where
  Var := Option C.Var
  arg z i := match i with
    | none => unary z.2.val
    | some j => C.arg z.1 j
  size z := C.size z.1
  cap m := C.cap m + a.bound.choose m
  poly := C.poly.add a.bound.choose_spec.1
  bounded z i := by
    have := a.bound.choose_spec.2 z.1
    cases i with
    | none =>
      simp only [unary,List.length_replicate]
      exact (z.2.isLt.le.trans this).trans (Nat.le_add_left _ _)
    | some j => exact (C.bounded z.1 j).trans (Nat.le_add_right _ _)

theorem index_small (a : C.Small n) : (extend a).Small (fun z => z.2.val) :=
  argument (extend a) none

theorem Easy.weaken {f : X → Word} (hf : C.Easy f) (a : C.Small n) :
    (extend a).Easy (fun z => f z.1) := by
  obtain ⟨J,j,p,src,o,T,hT,h⟩ := hf
  let u : J → Option (extend a).Var := fun i => (src i).map some
  refine ⟨J,j,p,u,o,T,hT,?_⟩
  intro z
  have e : (extend a).initial u z = C.initial src z.1 := by
    funext i
    unfold initial u
    cases src i <;> rfl
  rw [e]
  exact h z.1

def outer (src : I → Option (Option C.Var)) (i : I) := (src i).join

def inner (src : I → Option (Option C.Var)) (i : I) : Option Bool :=
  match src i with
  | some none => some true
  | _ => none

def sources (src : I → Option (Option C.Var)) : Batch.All I → Option C.Var
  | .inl (.inr (false,i)) => outer (C := C) src i
  | _ => none

theorem split_initial (a : C.Small n) (src : I → Option (extend a).Var) (z : Index n) :
    (extend a).initial src z =
      Batch.merge (C.initial (outer (C := C) src) z.1) (unaryData (inner (C := C) src) z.2.val) := by
  funext i
  simp only [initial,Batch.merge,outer,inner,unaryData]
  change I → Option (Option C.Var) at src
  cases e : src i with
  | none => rfl
  | some b =>
    cases b with
    | none => rfl
    | some j => exact (List.append_nil _).symm

theorem source_off (src : I → Option (Option C.Var)) (x : X)
    (i : Batch.All I) (h : i ≠ .inl (.inl (.inl false))) :
    Batch.store (n x) (C.initial (outer (C := C) src) x) [] [] i =
      C.initial (sources (C := C) src) x i := by
  rcases i with (((b|i)|⟨b,i⟩)|u)
  · cases b
    · exact False.elim (h rfl)
    · rfl
  · rfl
  · cases b <;> rfl
  · rfl

end GraphCounts.While.Params
