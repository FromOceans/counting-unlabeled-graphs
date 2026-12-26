import GraphCounts.CarryLoop
import GraphCounts.FamilyRef

/-! The iteration context exposes an outer parameter bank, a countdown
and the previous output word. The count and word are separate ports. -/
namespace GraphCounts.While.Params
open Multi Binary Call Mark.Joint
variable {X I : Type} {C : Params X} {n : X → ℕ} {w : X → ℕ → Word}

def clockIndex (z : Index n) := n z.1 - (z.2.val+1)

def FitsLoop (a : C.Small n) (w : X → ℕ → Word) :=
  (extend a).Bound (fun z => (w z.1 (clockIndex z)).length)

noncomputable def stateCtx (a : C.Small n) (b : FitsLoop a w) : Params (Index n) where
  Var := Option (Option C.Var)
  arg z i := match i with
    | none => w z.1 (clockIndex z)
    | some j => (extend a).arg z j
  size z := C.size z.1
  cap m := (extend a).cap m + b.choose m
  poly := (extend a).poly.add b.choose_spec.1
  bounded z i := by
    cases i with
    | none => exact (b.choose_spec.2 z).trans (Nat.le_add_left _ _)
    | some j => exact ((extend a).bounded z j).trans (Nat.le_add_right _ _)

theorem state_preserves (a : C.Small n) (b : FitsLoop a w) :
    Preserves (extend a) (stateCtx a b) id := by
  intro f h
  obtain ⟨J,j,p,src,o,T,hT,e⟩ := h
  let u : J → Option (stateCtx a b).Var := fun i => (src i).map some
  refine ⟨J,j,p,u,o,T,hT,fun z => ?_⟩
  have eq : (stateCtx a b).initial u z = (extend a).initial src z := by
    funext i; unfold initial u; cases src i <;> rfl
  rw [eq]
  exact e z

theorem clock_small (a : C.Small n) : (extend a).Small (clockIndex (n := n)) :=
  (a.weaken a).sub (Small.add (index_small a) (Small.const _ 1))

namespace SourceSplit

def fixed (src : I → Option (Option (Option C.Var))) (i : I) := (src i).join.join

def counter {V : Type} (src : I → Option (Option (Option V))) (i : I) : Option Bool :=
  match src i with
  | some (some none) => some true
  | _ => none

def mask {V : Type} (src : I → Option (Option (Option V))) (i : I) : Bool :=
  match src i with
  | some none => true
  | _ => false

theorem split (a : C.Small n) (b : FitsLoop a w) (src : I → Option (stateCtx a b).Var)
    (z : Index n) : (stateCtx a b).initial src z =
      Carry.startData (counter src) (mask src) z.2.val (C.initial (fixed (C := C) src) z.1)
        (w z.1 (clockIndex z)) := by
  funext i
  change I → Option (Option (Option C.Var)) at src
  have eq (v : Option (Option (Option C.Var))) :
      (stateCtx a b).get z v = C.get z.1 v.join.join ++
        (unaryData (counter (fun _ : I => v)) z.2.val i ++
          Carry.copies (mask (fun _ : I => v)) (w z.1 (clockIndex z)) i) := by
    rcases v with _|(_|(_|j))
    · rfl
    · rfl
    · exact (List.append_nil _).symm
    · exact (List.append_nil _).symm
  exact eq (src i)
def ports (src : I → Option C.Var) : Batch.Ports I → Option C.Var
  | .inr (false,i) => src i
  | _ => none

theorem off (src : I → Option C.Var) (x : X) (i : Batch.Ports I)
    (h : i ≠ .inl (.inl false)) :
    Batch.ready (n x) (C.initial src x) [] i =
      C.initial (ports (C := C) src) x i := by
  rcases i with ((b|i)|⟨b,i⟩)
  · cases b
    · exact False.elim (h rfl)
    · rfl
  · rfl
  · cases b <;> rfl

end SourceSplit

theorem iterate_word (a : C.Small n) (b : FitsLoop a w)
    (e : ∀ x, w x 0 = [])
    (step : (stateCtx a b).Easy (fun z => w z.1 (clockIndex z+1))) :
    C.Easy (fun x => w x (n x)) := by
  classical
  obtain ⟨I,_,p,src,o,T,ht,k⟩ := step
  let s := SourceSplit.fixed (C := C) src
  let it := SourceSplit.counter src
  let m := SourceSplit.mask src
  let R := (stateCtx a b).cap
  have hr : NatPolynomial R := (stateCtx a b).poly
  have cost := (hr.mul ((((NatPolynomial.const 16).mul hr).add
    ((NatPolynomial.const 3).mul ht)).add (.const 17))).add (.const 1)
  have rev : C.Easy (fun x => (w x (n x)).reverse) := by
    apply Easy.feed a (Carry.loop p it m o) (SourceSplit.ports (C := C) s)
      (.inl (.inl false)) (.inl (.inl true))
      (fun x => Batch.ready (n x) (C.initial s x) []) (fun _ => rfl)
      (fun x i h => SourceSplit.off (n := n) (C := C) s x i h) cost
    intro x
    have le : n x ≤ R (C.size x) :=
      ((a.bound.choose_spec.2 x).trans (Nat.le_add_left _ _)).trans (Nat.le_add_right _ _)
    have fit : Fits (C.initial s x) (R (C.size x)) :=
      fun j => ((C.initial_fits s x j).trans (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _)
    let u := fun i => w x (n x-i)
    have act (i : ℕ) (hi : i < n x) :
        Carry.Step p it m o (C.initial s x) (R (C.size x)) (T (C.size x)) i (u (i+1)) (u i) := by
      let z : Index n := ⟨x,⟨i,hi⟩⟩
      have g := k z
      rw [SourceSplit.split] at g
      have v : clockIndex z + 1 = n x-i := by
        change n x-(i+1)+1 = _
        omega
      dsimp only at g
      rw [v] at g
      exact ⟨(b.choose_spec.2 z).trans (Nat.le_add_left _ _),g⟩
    have g := Carry.loop_exec p it m o u fit le act
    simp only [u,Nat.sub_self,Nat.sub_zero,e,List.reverse_nil] at g
    exact ⟨_,g.weaken (Nat.add_le_add (Nat.mul_le_mul_right _ le) le_rfl),rfl⟩
  simpa only [List.reverse_reverse] using rev.reverse

end GraphCounts.While.Params
