import GraphCounts.BinaryGroups
import GraphCounts.TapeBoundary

/-! Read the sizes of endpoint and successor relations from a joint target. -/
namespace GraphCounts.Decode.Row.Tables
open Finset Tableau
variable {c t K m : ℕ} [NeZero m] {T : Tables c t K}

theorem fiber_card {g : (T.layout m).Assignment} {n u} (fit : (T.layout m).Fits n u g)
    (j : Fin t) (i : Fin (c+(K+K))) (hi : i ∈ (T.layout m).groups (some j)) :
    (T.rowFiber g j i).card = u.cycles i := by
  have e := (T.fiber_perm g j i hi).length_eq.symm.trans (fit.2.1 i)
  simpa [encoded] using e

structure UnaryGroup (T : Tables c t K) (m : ℕ) [NeZero m] where
  table : Fin t
  group : Fin (c+(K+K))
  owned : group ∈ (T.layout m).groups (some table)
  coord : ℕ
  schema : T.schema table = {coord}

noncomputable def UnaryGroup.values (a : UnaryGroup T m) (g : (T.layout m).Assignment) :=
  (T.rowFiber g a.table a.group).image fun x => extendRow _ x a.coord

theorem UnaryGroup.card (a : UnaryGroup T m) {g n u} (fit : (T.layout m).Fits n u g) :
    (a.values g).card = u.cycles a.group := by
  rw [values,card_image_of_injective, fiber_card fit _ _ a.owned]
  intro x y eq
  funext z
  obtain ⟨z,hz⟩ := z
  have e : z = a.coord := by simpa [a.schema] using hz
  subst z
  simpa [extendRow,hz] using eq

theorem BinaryGroup.card (a : BinaryGroup T m) {g n u} (fit : (T.layout m).Fits n u g) :
    (a.relation g).card = u.cycles a.group := by
  rw [relation,card_image_of_injective _ a.endpoints_injective,fiber_card fit _ _ a.owned]

structure MarkerGroups (T : Tables c t K) (m : ℕ) [NeZero m] where
  first : UnaryGroup T m
  last : UnaryGroup T m
  succ : BinaryGroup T m

namespace MarkerGroups
variable {d : ℕ} (a : MarkerGroups T (d+1))

noncomputable def read (g : (T.layout (d+1)).Assignment) : Markers (d+1) :=
  ⟨a.first.values g,a.last.values g,a.succ.relation g⟩

def check (u : Target (c+(K+K))) :=
  decide (u.cycles a.first.group = 1 ∧ u.cycles a.last.group = 1 ∧ u.cycles a.succ.group = d)

def compatible (b : Markers (d+1)) (s : Binary (d+1)) :=
  (∀ x ∈ b.first, ∀ y, (y,x) ∉ s) ∧ (∀ x ∈ b.last, ∀ y, (x,y) ∉ s) ∧
  (∀ x y, (x,y) ∈ b.succ → (x,y) ∈ s) ∧
  ∀ x y z, (x,y) ∈ b.succ → (x,z) ∈ s → (z,y) ∉ s

theorem check_iff {g n u} (fit : (T.layout (d+1)).Fits n u g)
    {s : Binary (d+1)} (h : StrictOrderTable s) :
    (a.check u = true ∧ compatible (a.read g) s) ↔ a.read g = markers h := by
  rw [← markers_valid_iff h]
  simp only [check,decide_eq_true_eq,Markers.Valid,compatible,read,
    a.first.card fit,a.last.card fit,a.succ.card fit,and_assoc]

open Tape

/-- Use one order for time and space, with its three auxiliary groups read
from the same fitting assignment. The grid has one extension per accepted input. -/
noncomputable def checkedGridEquiv {A Q W : Type} {g n u}
    (fit : (T.layout (d+1)).Fits n u g) {s : Binary (d+1)} (h : StrictOrderTable s)
    (sizes : a.check u = true) (constraints : compatible (a.read g) s)
    (input : W → Fin (d+1) → A) (start : Q) (accept : Q → Prop) (r : Rule A Q) :
    {z : W × (Fin (d+1) → Fin (d+1) → Tape.Cell A Q) //
      boundaryGrid input start accept r (a.read g) (a.read g) z.1 z.2} ≃
      accepts (startConfig h input start) (Tape.step (moveOn h) r) (fun c => accept c.state) d := by
  have valid := (markers_valid_iff h _).mpr ((a.check_iff fit h).mp ⟨sizes,constraints⟩)
  exact boundaryGridEquiv h input start accept h r _ _ valid valid

end MarkerGroups
end GraphCounts.Decode.Row.Tables
