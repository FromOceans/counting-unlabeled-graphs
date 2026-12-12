import GraphCounts.TableFibers

/-! Compile finitely many relation schemas with separate finite sets of row labels
into a single table layout with shared auxiliary groups. -/
namespace GraphCounts.Decode.Row.Colored
open Finset
variable {J : Type} [Fintype J] (C : J → Type) [∀ j, Fintype (C j)]
variable {K : ℕ} (S : J → Finset ℕ) (bound : ∀ j, S j ⊆ range K)

noncomputable def tables : Tables (Fintype.card (Sigma C)) (Fintype.card J) K where
  relation i := Fintype.equivFin J (((Fintype.equivFin (Sigma C)).symm i).1)
  schema j := S ((Fintype.equivFin J).symm j)
  bounded _ := bound _

variable {m : ℕ} [NeZero m]

noncomputable def group (j : J) (v : C j) :=
  Fin.castAdd (K+K) (Fintype.equivFin (Sigma C) ⟨j,v⟩)

theorem group_mem (j : J) (v : C j) :
    group (K := K) C j v ∈ ((tables C S bound).layout m).groups (some (Fintype.equivFin J j)) := by
  simp [group,Layout.groups,Tables.layout,Tables.owner,tables]

/-- The data groups belonging to a relation are in bijection with its colors.
Auxiliary groups cannot receive a row. -/
noncomputable def groupEquiv (j : J) : C j ≃
    ↥(((tables C S bound).layout m).groups (some (Fintype.equivFin J j))) := by
  let f (v : C j) := (⟨group (K := K) C j v,group_mem C S bound j v⟩ :
    ↥(((tables C S bound).layout m).groups (some (Fintype.equivFin J j))))
  apply Equiv.ofBijective f
  constructor
  · intro v w h
    have e := congrArg (fun z => z.val.val) h
    have e' : Fintype.equivFin (Sigma C) ⟨j,v⟩ = Fintype.equivFin (Sigma C) ⟨j,w⟩ := Fin.ext e
    exact sigma_mk_injective ((Fintype.equivFin (Sigma C)).injective e')
  · rintro ⟨i,hi⟩
    revert hi
    refine Fin.addCases ?_ ?_ i
    · intro a ha
      obtain ⟨⟨b,v⟩,rfl⟩ := (Fintype.equivFin (Sigma C)).surjective a
      have eq : b = j := by
        simpa [Layout.groups,Tables.layout,Tables.owner,tables] using ha
      subst b
      exact ⟨v,rfl⟩
    · intro a ha
      simp [Layout.groups,Tables.layout,Tables.owner] at ha

/-- Choosing a color independently for every typed row gives precisely one
assignment of the entire concrete layout, and all assignments arise this way. -/
noncomputable def assignmentEquiv :
    ((j : J) → (↥(S j) → Fin m) → C j) ≃ ((tables C S bound).layout m).Assignment := by
  apply Equiv.piCongr (Fintype.equivFin J)
  intro j
  apply Equiv.arrowCongr _ (groupEquiv C S bound j)
  change (↥(S j) → Fin m) ≃ ↥(rowCodes m K (S ((Fintype.equivFin J).symm (Fintype.equivFin J j))))
  rw [Equiv.symm_apply_apply]
  exact rowEquiv m K (S j)

open Mark.Joint

/-- A single graph-query menu counts typed colorings whose fitting target
passes the given numerical predicate. -/
theorem count_colorings [NeZero K]
    (extra : (Fin (Fintype.card (Sigma C)+(K+K)) → ℕ) → Target _ → Bool)
    (v : ↥(menuQueries (fun b : Accepted
      (fun n u => ((tables C S bound).scheme m).check n u && extra n u)
      (Tables.groupBudget m K) => sizes b.val)) → ℕ)
    (hv : ∀ q, v q = a q.val) :
    ((tables C S bound).layout m).countMenu (fun b : Accepted
      (fun n u => ((tables C S bound).scheme m).check n u && extra n u)
      (Tables.groupBudget m K) => sizes b.val) (fun b => target b.val) v =
      Nat.card {f : (j : J) → (↥(S j) → Fin m) → C j // ∃ n u,
        extra n u = true ∧ ((tables C S bound).layout m).Fits n u
          (assignmentEquiv C S bound f)} := by
  rw [(tables C S bound).count_unbounded extra v hv]
  exact Nat.card_congr ((assignmentEquiv C S bound).subtypeEquiv (fun _ => Iff.rfl)).symm

end GraphCounts.Decode.Row.Colored
