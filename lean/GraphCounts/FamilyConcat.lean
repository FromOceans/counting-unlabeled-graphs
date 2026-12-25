import GraphCounts.FamilyIndex

/-! Polynomial concatenation over a bounded dependent index. The body
may use all outer parameters and has one uniform time bound. -/
namespace GraphCounts.While.Params
open Multi Binary Mark.Joint Call
variable {X : Type} {C : Params X} {n : X → ℕ}

theorem concat (a : C.Small n) {f : Index n → Word} (b : (extend a).Easy f) :
    C.Easy (fun x => Batch.chunks (fun i : Fin (n x) => f ⟨x,i⟩)) := by
  classical
  obtain ⟨I,_,p,src,o,T,ht,e⟩ := b
  let fixed := outer (C := C) src
  let index := inner (C := C) src
  let r := (extend a).cap
  have hr : NatPolynomial r := (extend a).poly
  have c := (((NatPolynomial.const 16).mul hr).add ((NatPolynomial.const 5).mul ht)).add (.const 15)
  apply Easy.feed a (Batch.loop p index o) (sources (C := C) src)
    (.inl (.inl (.inl false))) (.inr ())
    (fun x => Batch.store (n x) (C.initial fixed x) [] []) (fun _ => rfl)
    (fun x i h => source_off (n := n) (C := C) src x i h) ((hr.mul c).add (.const 1))
  intro x
  have u : n x ≤ r (C.size x) :=
    (a.bound.choose_spec.2 x).trans (Nat.le_add_left _ _)
  have v : Fits (C.initial fixed x) (r (C.size x)) :=
    fun i => (C.initial_fits fixed x i).trans (Nat.le_add_right _ _)
  have q (i : Fin (n x)) : Batch.Returns p index o (C.initial fixed x)
      (T (C.size x)) i.val (f ⟨x,i⟩) := by
    have z := e ⟨x,i⟩
    rw [split_initial] at z
    exact z
  have g := Batch.loop_exec p index o (r (C.size x)) (T (C.size x))
    (C.initial fixed x) [] (fun i => f ⟨x,i⟩) v u q
  rw [List.append_nil] at g
  exact ⟨_,g.weaken (Nat.add_le_add (Nat.mul_le_mul_right _ u) le_rfl),rfl⟩

theorem Small.weaken {f : X → ℕ} (h : C.Small f) (a : C.Small n) :
    (extend a).Small (fun z => f z.1) := Easy.weaken h a

theorem Small.const (C : Params X) (k : ℕ) : C.Small (fun _ => k) :=
  Params.const C (unary k)

theorem Small.poly {f : X → ℕ} (h : C.Small f) {p : ℕ → ℕ} (hp : NatPolynomial p) :
    C.Small (fun x => p (f x)) := by
  induction hp with
  | const k => exact Small.const _ _
  | var => exact h
  | add _ _ a b => exact a.add b
  | mul _ _ a b => exact a.mul b

theorem root_poly {p : ℕ → ℕ} (hp : NatPolynomial p) : root.Small p :=
  Small.poly (f := id) (argument root ()) hp

end GraphCounts.While.Params
