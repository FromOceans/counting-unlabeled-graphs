import GraphCounts.FamilySelect

/-! Uniform tests and conditional binary outputs. A test need only
compute a witness whose positivity is equivalent to the predicate. -/
namespace GraphCounts.While.Params
open Finset
variable {X Y : Type} {C : Params X} {P Q : X → Prop} {x y : X → ℕ}

def Checks (C : Params X) (P : X → Prop) :=
  ∃ f : X → ℕ, C.Small f ∧ ∀ z, 0 < f z ↔ P z

theorem Checks.congr (h : C.Checks P) (e : ∀ z, P z ↔ Q z) : C.Checks Q := by
  obtain ⟨f,b,u⟩ := h
  exact ⟨f,b,fun z => (u z).trans (e z)⟩

theorem Checks.const (C : Params X) (P : Prop) : C.Checks (fun _ => P) := by
  classical
  exact ⟨_,Small.const C (if P then 1 else 0),by intro z; by_cases h : P <;> simp [h]⟩

theorem Checks.and (h : C.Checks P) (k : C.Checks Q) :
    C.Checks (fun z => P z ∧ Q z) := by
  obtain ⟨f,b,u⟩ := h
  obtain ⟨g,c,v⟩ := k
  exact ⟨_,b.mul c,fun z => by simp [u,v]⟩

theorem Checks.or (h : C.Checks P) (k : C.Checks Q) :
    C.Checks (fun z => P z ∨ Q z) := by
  obtain ⟨f,b,u⟩ := h
  obtain ⟨g,c,v⟩ := k
  exact ⟨_,b.add c,fun z => by dsimp only; rw [← u,← v]; omega⟩

theorem Checks.not (h : C.Checks P) : C.Checks (fun z => ¬P z) := by
  obtain ⟨f,b,u⟩ := h
  exact ⟨_,(Small.const C 1).sub b,fun z => by dsimp only; rw [← u]; omega⟩

theorem Checks.choose [∀ z, Decidable (P z)] (h : C.Checks P)
    (a : C.Large x) (b : C.Large y) :
    C.Large (fun z => if P z then x z else y z) := by
  obtain ⟨f,c,u⟩ := h
  unfold Large
  convert c.large.branch a b using 1
  funext z
  simp only [u]
  split <;> rfl

theorem Small.lt (a : C.Small x) (b : C.Small y) :
    C.Checks (fun z => x z < y z) :=
  ⟨_,b.sub a,fun _ => by omega⟩

theorem Small.le (a : C.Small x) (b : C.Small y) :
    C.Checks (fun z => x z ≤ y z) :=
  (b.lt a).not.congr (fun _ => not_lt)

theorem Small.eq (a : C.Small x) (b : C.Small y) :
    C.Checks (fun z => x z = y z) :=
  ((a.le b).and (b.le a)).congr (fun _ => le_antisymm_iff.symm)

theorem Checks.all (L : List Y) (p : X → Y → Prop)
    (h : ∀ e ∈ L, C.Checks (fun z => p z e)) :
    C.Checks (fun z => ∀ e ∈ L, p z e) := by
  induction L with
  | nil => simpa using Checks.const C True
  | cons e L ih =>
    simp only [List.forall_mem_cons] at h ⊢
    exact h.1.and (ih h.2)

theorem Checks.any (L : List Y) (p : X → Y → Prop)
    (h : ∀ e ∈ L, C.Checks (fun z => p z e)) :
    C.Checks (fun z => ∃ e ∈ L, p z e) := by
  apply (Checks.all L (fun z e => ¬p z e) (fun e he => (h e he).not)).not.congr
  intro z
  simp

theorem Checks.finite [Fintype Y] (p : X → Y → Prop)
    (h : ∀ e, C.Checks (fun z => p z e)) : C.Checks (fun z => ∀ e, p z e) := by
  simpa using Checks.all (univ : Finset Y).toList p (fun e _ => h e)

end GraphCounts.While.Params
