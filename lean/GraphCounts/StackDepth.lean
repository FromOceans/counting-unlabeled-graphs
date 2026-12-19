import GraphCounts.StackPoly

/-! Every dispatch adds at most one bit per stack. This gives a bound
for resetting an arbitrary finite workspace between invocations. -/
namespace GraphCounts.While
open Multi Binary Mark.Joint
variable {I A : Type}

theorem Exec.fits {p : Code I A} {s t : Stacks I A} {n b : ℕ}
    (h : Exec p s t n) (a : Fits s b) : Fits t (b+n) := by
  induction h generalizing b with
  | act => exact update_fits a _
  | seq _ _ f g | more _ _ _ f g =>
    intro i
    exact (g (f a) i).trans (by omega)
  | yes _ _ f | no _ _ f =>
    intro i
    exact (f a i).trans (by omega)
  | stop =>
    intro i
    exact (a i).trans (by omega)

theorem Realizes.length {p : Code I Bool} {src : I → Option Bool} {out : I}
    {f : ℕ → Word} {T : ℕ → ℕ} (h : Realizes p src out f T) (n : ℕ) :
    (f n).length ≤ n+T n := by
  obtain ⟨s,k,e,b,w⟩ := h n
  rw [← w]
  exact (e.fits (unary_fits src n) out).trans (by omega)

theorem StackPoly.length {f : ℕ → Word} (h : StackPoly f) :
    ∃ r : ℕ → ℕ, NatPolynomial r ∧ ∀ n, (f n).length ≤ r n := by
  obtain ⟨_,_,_,_,_,_,hT,e⟩ := h
  exact ⟨_,NatPolynomial.var.add hT,e.length⟩

namespace Call

abbrev Port (I : Type) := Bool ⊕ I
abbrev Prog (I : Type) := Code (Port I) Bool

def frame (x y : Word) (s : Stacks I Bool) : Stacks (Port I) Bool
  | .inl false => x
  | .inl true => y
  | .inr i => s i

def unary (n : ℕ) : Word := List.replicate n true

def blank (I : Type) : Stacks I Bool := fun _ => []

theorem frame_eq (x y : Word) (s : Stacks I Bool) :
    frame x y s = Space.join (fun b : Bool => if b then y else x) s := by
  funext i
  rcases i with (b|i)
  · cases b <;> rfl
  · rfl

theorem run {p : Code I Bool} {s t : Stacks I Bool} {n : ℕ}
    (h : Exec p s t n) (x y : Word) :
    Exec ((Space.right Bool I).lift p) (frame x y s) (frame x y t) n := by
  rw [frame_eq,frame_eq]
  exact Space.run_right h _

end Call
end GraphCounts.While
