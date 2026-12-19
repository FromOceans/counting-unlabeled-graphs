import GraphCounts.StackWhile

/-! The program counter ranges over a finite list of continuations.
Loops revisit the same entry without growing that list. -/
namespace GraphCounts.While
open Multi
variable {I A : Type}

def positions : Code I A → PC I A → List (PC I A)
  | .act f,k => [.act f::k]
  | .seq p q,k => (.seq p q::k)::(positions p (q::k) ++ positions q k)
  | .branch b p q,k => (.branch b p q::k)::(positions p k ++ positions q k)
  | .loop b p,k => (.loop b p::k)::positions p (.loop b p::k)

theorem entry (p : Code I A) (k : PC I A) : p::k ∈ positions p k := by
  cases p <;> simp [positions]

theorem positions_closed (p : Code I A) (k x : PC I A) (v : Column I A)
    (h : x ∈ positions p k) :
    (dispatch x v).1 = k ∨ (dispatch x v).1 ∈ positions p k := by
  induction p generalizing k with
  | act f =>
    simp [positions] at h
    subst x
    exact Or.inl rfl
  | seq p q a b =>
    simp only [positions,List.mem_cons,List.mem_append] at h ⊢
    rcases h with rfl|hp|hq
    · exact Or.inr (Or.inr (Or.inl (entry _ _)))
    · rcases a _ hp with e|m
      · rw [e]
        exact Or.inr (Or.inr (Or.inr (entry _ _)))
      · exact Or.inr (Or.inr (Or.inl m))
    · exact (b _ hq).imp_right (fun m => Or.inr (Or.inr m))
  | branch f p q a b =>
    simp only [positions,List.mem_cons,List.mem_append] at h ⊢
    rcases h with rfl|hp|hq
    · simp only [dispatch]
      split
      · exact Or.inr (Or.inr (Or.inl (entry _ _)))
      · exact Or.inr (Or.inr (Or.inr (entry _ _)))
    · exact (a _ hp).imp_right (fun m => Or.inr (Or.inl m))
    · exact (b _ hq).imp_right (fun m => Or.inr (Or.inr m))
  | loop f p a =>
    simp only [positions,List.mem_cons] at h ⊢
    rcases h with rfl|hp
    · simp only [dispatch]
      split
      · exact Or.inr (Or.inr (entry _ _))
      · exact Or.inl rfl
    · exact Or.inr (a _ hp)

abbrev Label (p : Code I A) := {x : PC I A // x ∈ []::positions p []}

noncomputable instance (p : Code I A) : Fintype (Label p) := by
  classical
  exact Fintype.ofFinite _

def jump {p : Code I A} (x : Label p) (v : Column I A) : Label p :=
  ⟨(dispatch x.val v).1,by
    rcases List.mem_cons.mp x.property with h|h
    · rw [h]
      exact List.mem_cons_self
    · exact List.mem_cons.mpr (positions_closed p [] _ v h)⟩

end GraphCounts.While
