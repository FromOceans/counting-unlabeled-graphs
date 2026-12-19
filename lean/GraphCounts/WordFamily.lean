import GraphCounts.PolynomialCounter

/-! A family of word computations with finitely many unary parameters.
The index type is semantic only. A program sees just the selected unary
inputs, and the runtime bound depends only on the designated size. -/
namespace GraphCounts.While
open Multi Binary Mark.Joint Call

structure Params (X : Type) where
  Var : Type
  arg : X → Var → ℕ
  size : X → ℕ
  cap : ℕ → ℕ
  poly : NatPolynomial cap
  bounded : ∀ x i, arg x i ≤ cap (size x)

namespace Params
variable {X I : Type} (C : Params X)

def get (x : X) : Option C.Var → ℕ
  | none => 0
  | some i => C.arg x i

def initial (src : I → Option C.Var) (x : X) : Stacks I Bool :=
  fun i => unary (C.get x (src i))

theorem initial_fits (src : I → Option C.Var) (x : X) :
    Fits (C.initial src x) (C.cap (C.size x)) := by
  intro i
  simp only [initial,unary,List.length_replicate]
  cases src i with
  | none => exact Nat.zero_le _
  | some j => exact C.bounded x j

def Produces (p : Code I Bool) (src : I → Option C.Var) (o : I) (f : X → Word)
    (T : ℕ → ℕ) :=
  ∀ x, ∃ s, Within p (C.initial src x) s (T (C.size x)) ∧ s o = f x

def Easy (f : X → Word) :=
  ∃ (I : Type) (_ : Fintype I) (p : Code I Bool) (src : I → Option C.Var)
    (o : I) (T : ℕ → ℕ), NatPolynomial T ∧ C.Produces p src o f T

def Small (f : X → ℕ) := C.Easy (fun x => unary (f x))

def Bound (f : X → ℕ) := ∃ T : ℕ → ℕ, NatPolynomial T ∧ ∀ x, f x ≤ T (C.size x)

variable {C}

theorem Easy.length {f : X → Word} (h : C.Easy f) : C.Bound (fun x => (f x).length) := by
  obtain ⟨_,_,_,src,o,_,ht,h⟩ := h
  refine ⟨_,C.poly.add ht,fun x => ?_⟩
  obtain ⟨s,⟨k,e,b⟩,w⟩ := h x
  dsimp only; rw [← w]
  exact (e.fits (C.initial_fits src x) o).trans (Nat.add_le_add le_rfl b)

theorem Small.bound {f : X → ℕ} (h : C.Small f) : C.Bound f := by
  simpa only [unary,List.length_replicate] using Easy.length h

theorem argument (C : Params X) (i : C.Var) : C.Small (fun x => C.arg x i) := by
  refine ⟨Unit,inferInstance,last,fun _ => some i,(),_,.const 1,fun x => ?_⟩
  exact ⟨_,(Exec.act _ _).within,rfl⟩

theorem const (C : Params X) (w : Word) : C.Easy (fun _ => w) :=
  ⟨Unit,inferInstance,writeConst w,fun _ => none,(),_,.const (2*w.length+1),
    fun _ => ⟨_,(writeConst_exec w).within,rfl⟩⟩

def root : Params ℕ := ⟨Unit,fun n _ => n,id,id,.var,fun _ _ => le_rfl⟩

theorem to_stack {f : ℕ → Word} (h : root.Easy f) : StackPoly f := by
  obtain ⟨I,a,p,src,o,T,ht,h⟩ := h
  let s : I → Option Bool := fun i => (src i).map (fun _ => true)
  refine ⟨I,a,p,s,o,T,ht,fun n => ?_⟩
  have e : unaryData s n = root.initial src n := by
    funext i
    simp only [s,unaryData,initial]
    cases src i <;> rfl
  rw [e]
  obtain ⟨t,⟨k,u,b⟩,w⟩ := h n
  exact ⟨t,k,u,b,w⟩

end Params
end GraphCounts.While
