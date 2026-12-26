import GraphCounts.TrackRun

/-! Equivalence between fixed-stack programs and a single tape with
two input tracks. All costs use the same external size parameter. -/
namespace GraphCounts.WordTape
open While While.Params Binary Mark.Joint

variable {X : Type} {C : Params X} {x y f : X → Word} {P : X → Prop}

theorem to_stacks (a : C.Easy x) (b : C.Easy y) (h : Computes C.size x y f) :
    C.Easy f := by
  classical
  obtain ⟨T,hT,A,Q,_,_,M,enc,_,be,e⟩ := h
  obtain ⟨r,hr,ar⟩ := a.length
  obtain ⟨l,hl,bl⟩ := b.length
  have w : C.Easy (fun z => (f z).reverse) := by
    apply a.combine b (runner M enc) (.inr .out)
      ((((NatPolynomial.const 6).mul (hr.add hl)).add ((NatPolynomial.const 6).mul hT)).add
        (.const 15))
    intro z
    obtain ⟨s,u,v⟩ := run_exec M enc be (x z) (y z) (f z) (T (C.size z)) (e z)
    exact ⟨s,u.weaken (Nat.add_le_add (Nat.add_le_add
      (Nat.mul_le_mul_left 6 (Nat.add_le_add (ar z) (bl z))) le_rfl) le_rfl),v⟩
  simpa only [List.reverse_reverse] using w.reverse

theorem computes_iff (a : C.Easy x) (b : C.Easy y) (v : C.Var → Bool)
    (args : ∀ z i, C.arg z i = if v i then y z else x z) :
    Computes C.size x y f ↔ C.Easy f :=
  ⟨to_stacks a b,to_tape a b v args⟩

def Decides {X : Type} (size : X → ℕ) (x y : X → Word) (P : X → Prop) :=
  ∃ b : X → Bool, (∀ z, b z = true ↔ P z) ∧ Computes size x y (fun z => [b z])

theorem decides_iff (a : C.Easy x) (b : C.Easy y) (v : C.Var → Bool)
    (args : ∀ z i, C.arg z i = if v i then y z else x z) :
    Decides C.size x y P ↔ C.Checks P := by
  constructor
  · rintro ⟨u,e,t⟩
    exact ((to_stacks a b t).bit (Small.const C 0)).congr (fun z => by simp [e])
  · rintro ⟨u,t,e⟩
    refine ⟨fun z => decide (0 < u z),fun z => decide_eq_true_iff.trans (e z),?_⟩
    apply to_tape a b v args
    convert t.large.branch (Params.const C [true]) (Params.const C [false]) using 1
    funext z
    split <;> rename_i h₀ <;> simp [h₀]

open Padding

theorem word_compute (f : Word → Word) :
    Computes scale id (fun _ => []) f ↔ input.Easy f :=
  computes_iff (C := input) (argument input ()) (Params.const input [])
    (fun _ => false) (fun _ _ => rfl)

theorem word_decide (L : Word → Prop) :
    Decides scale id (fun _ => []) L ↔ DetE L :=
  decides_iff (C := input) (argument input ()) (Params.const input [])
    (fun _ => false) (fun _ _ => rfl)

def Verifies {q : ℕ → ℕ} (P : Sample q → Prop) :=
  Decides (fun z => scale z.1) Sigma.fst (fun z => List.ofFn z.2) P

theorem verify_iff {q : ℕ → ℕ} (h : NatPolynomial q) (P : Sample q → Prop) :
    Verifies P ↔ (binaryCert h).Checks P :=
  decides_iff (C := binaryCert h) (argument (binaryCert h) false)
    (argument (binaryCert h) true) id (by intro z i; cases i <;> rfl)

end GraphCounts.WordTape
