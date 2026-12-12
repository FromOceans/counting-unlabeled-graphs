import GraphCounts.GridClause
import GraphCounts.ArgumentLinks

/-! Coherent copies of a relation on different coordinate subsets. -/
namespace GraphCounts.Tableau
open Decode.Row Finset
variable {m k : ℕ} (L : Links m k) (base : Role k) (role : ℕ → Role k)

def renameRow (S : Finset ℕ) : (↥S → Fin m) ≃ (↥S → Fin m) :=
  Equiv.piCongrRight fun a => L.val base (role a.val)

variable {S T : Finset ℕ}

/-- A common-domain table transported to different sets of argument positions
has a unique copy satisfying every link-guarded comparison. -/
def copyGuard (e : ↥S ≃ ↥T) (f : (↥S → Fin m) → Bool) (g : (↥T → Fin m) → Bool) :=
  ∀ x y, (∀ a : ↥S, L.val (role a.val) (role (e a).val) (x a) = y (e a)) → f x = g y

theorem copyGuard_iff (e : ↥S ≃ ↥T) (f : (↥S → Fin m) → Bool) (g : (↥T → Fin m) → Bool) :
    copyGuard L role e f g ↔ ∀ z : ↥T → Fin m,
      f (renameRow L base role S (z ∘ e)) = g (renameRow L base role T z) := by
  constructor
  · intro h z
    exact h _ _ fun a => link_comp L base (role a.val) (role (e a).val) (z (e a))
  · intro h x y guard
    let z := (renameRow L base role T).symm y
    have hy : renameRow L base role T z = y := Equiv.apply_symm_apply _ _
    have hx : renameRow L base role S (z ∘ e) = x := by
      funext a
      apply (L.val (role a.val) (role (e a).val)).injective
      exact (link_comp L base _ _ (z (e a))).trans ((congrFun hy (e a)).trans (guard a).symm)
    rw [← hx,← hy]
    exact h z

theorem unique_copy (e : ↥S ≃ ↥T) (f : (↥S → Fin m) → Bool) :
    ∃! g, copyGuard L role e f g := by
  let F := fun z : ↥T → Fin m => f (renameRow L 0 role S (z ∘ e))
  let p := renameRow L 0 role T
  refine ⟨F ∘ p.symm,(copyGuard_iff L 0 role e f _).mpr ?_,?_⟩
  · intro z
    change F z = F (p.symm (p z))
    rw [p.symm_apply_apply]
  · intro g hg
    funext y
    have h := (copyGuard_iff L 0 role e f g).mp hg (p.symm y)
    change F (p.symm y) = g (p (p.symm y)) at h
    rw [p.apply_symm_apply] at h
    exact h.symm

variable {I : Type} (A : I → Finset ℕ) (sub : ∀ i, A i ⊆ S)
variable (atom : (i : I) → (↥(A i) → Fin m) → Bool)

def transported (i : I) (y : ↥(A i) → Fin m) :=
  atom i ((renameRow L base role (A i)).symm y)

theorem projected_transport (allow : (I → Bool) → Prop) :
    (∀ x, allow ((restriction S A sub).truth (transported L base role A atom) x)) ↔
      ∀ x, allow ((restriction S A sub).truth atom x) := by
  rw [(renameRow L base role S).surjective.forall]
  have eq (x : ↥S → Fin m) (i : I) :
      (restriction S A sub).project i (renameRow L base role S x) =
        renameRow L base role (A i) ((restriction S A sub).project i x) := rfl
  apply forall_congr'
  intro x
  apply iff_of_eq
  apply congrArg allow
  funext i
  rw [Projection.truth,transported,eq,Equiv.symm_apply_apply]
  rfl

theorem transported_copy (e : ↥S ≃ ↥T) (f : (↥S → Fin m) → Bool) :
    copyGuard L role e (fun x => f ((renameRow L base role S).symm x))
      (fun y => f (((renameRow L base role T).symm y) ∘ e)) := by
  rw [copyGuard_iff L base]
  intro z
  simp only [Equiv.symm_apply_apply]

namespace Tape.GridClause
variable {B Q : Type} {d : ℕ}

theorem linked_grid_iff (links : Links (d+1) k)
    (input : Fin (d+1) → B) (rows : Fin (d+1) → Fin (d+1) → Tape.Cell B Q)
    (b : Markers (d+1)) (start : Q) (accept : Q → Prop) (r : Rule B Q) :
    boundaryGrid id start accept r b b input rows ↔
      ∃! f : (↥(range 4) → Fin (d+1)) → {v // allow start accept r v},
        (restriction (range 4) coords GridClause.sub).Consistent
          (transported links base role coords (GridClause.atom input rows b))
          (allow start accept r) f := by
  rw [← Projection.unique_extension,projected_transport,projected_iff]

end Tape.GridClause
end GraphCounts.Tableau
