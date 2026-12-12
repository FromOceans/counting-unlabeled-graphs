import GraphCounts.ForbiddenPairs

/-! Compile projected Boolean atoms to concrete forbidden pairs in one layout. -/
namespace GraphCounts.Decode.Row.Tables
open Finset
variable {c t K m : ℕ} [NeZero m] {T : Tables c t K} {I : Type} [Fintype I]

/-- One clause table with allowed truth vectors as colors, and a Boolean
relation table for each atom. Atom tables may be shared across clauses. -/
structure Clause (T : Tables c t K) (m : ℕ) [NeZero m] (I : Type) where
  whole : Fin t
  part : I → Fin t
  sub : ∀ i, T.schema (part i) ⊆ T.schema whole
  allow : (I → Bool) → Prop
  label : {v // allow v} ≃ ↥((T.layout m).groups (some whole))
  bit : ∀ i, Bool ≃ ↥((T.layout m).groups (some (part i)))

namespace Clause
variable (q : Clause T m I)

def pair (v : {v // q.allow v}) (i : I) : T.ForbiddenPair (m := m) where
  left := q.whole
  right := q.part i
  a := (q.label v).val
  b := (q.bit i (!(v.val i))).val
  ha := (q.label v).property
  hb := (q.bit i (!(v.val i))).property

noncomputable def pairs : List (T.ForbiddenPair (m := m)) := by
  classical
  exact (univ : Finset ({v // q.allow v} × I)).toList.map fun z => q.pair z.1 z.2

noncomputable def readLabel (g : (T.layout m).Assignment) (j : Fin t)
    (x : ↥(T.schema j) → Fin m) := g j (rowEquiv m K _ x)

theorem valid_iff (g : (T.layout m).Assignment) :
    (∀ p ∈ q.pairs, p.valid g) ↔ ∀ x i,
      (q.label.symm (readLabel g q.whole x)).val i =
        (q.bit i).symm (readLabel g (q.part i) (fun a => x ⟨a.val,q.sub i a.property⟩)) := by
  classical
  have memF (j) (x : ↥(T.schema j) → Fin m) (v : ↥((T.layout m).groups (some j))) :
      x ∈ T.rowFiber g j v.val ↔ readLabel g j x = v := by
    simp [rowFiber,readLabel,Subtype.ext_iff]
  have agree (i) (x : ↥(T.schema q.whole) → Fin m) (y : ↥(T.schema (q.part i)) → Fin m) :
      (∀ j ∈ T.schema q.whole ∩ T.schema (q.part i), extendRow _ x j = extendRow _ y j) ↔
        (fun a => x ⟨a.val,q.sub i a.property⟩) = y := by
    rw [inter_eq_right.mpr (q.sub i)]
    constructor
    · intro h
      funext a
      simpa [extendRow,a.property,q.sub i a.property] using h a.val a.property
    · rintro rfl a ha
      simp [extendRow,ha,q.sub i ha]
  constructor
  · intro h x i
    let v := q.label.symm (readLabel g q.whole x)
    let y : ↥(T.schema (q.part i)) → Fin m := fun a => x ⟨a.val,q.sub i a.property⟩
    have hp : q.pair v i ∈ q.pairs := List.mem_map.mpr ⟨(v,i),by simp,rfl⟩
    have hx := (memF q.whole x (q.label v)).mpr (q.label.apply_symm_apply _).symm
    have ne := h _ hp x hx y
    change v.val i = (q.bit i).symm (readLabel g (q.part i) y)
    by_contra bad
    have be : (q.bit i).symm (readLabel g (q.part i) y) = !(v.val i) := by
      revert bad
      cases v.val i <;> cases (q.bit i).symm (readLabel g (q.part i) y) <;> decide
    exact ne ((memF _ y _).mpr ((q.bit i).symm_apply_eq.mp be)) ((agree i x y).mpr rfl)
  · intro h p hp
    obtain ⟨⟨v,i⟩,_,rfl⟩ := List.mem_map.mp hp
    intro x hx y hy eq
    have ex := (memF q.whole x (q.label v)).mp hx
    have ey := (memF (q.part i) y (q.bit i (!(v.val i)))).mp hy
    obtain rfl := (agree i x y).mp eq
    have e := h x i
    rw [ex,ey,Equiv.symm_apply_apply,Equiv.symm_apply_apply] at e
    cases he : v.val i <;> simp [he] at e

end Clause
open Mark.Joint

/-- All listed clauses are enforced by one graph-query menu; every clause
may have a different finite atom type. -/
theorem count_clauses [NeZero K] {D : Type} {Atoms : D → Type}
    [∀ d, Fintype (Atoms d)] (qs : (d : D) → Clause T m (Atoms d)) (ds : List D)
    (v : ↥(menuQueries (fun b : Accepted
      (fun n u => (T.scheme m).check n u &&
        (ds.flatMap (fun d => (qs d).pairs)).all (fun p => p.check u))
      (groupBudget m K) => sizes b.val)) → ℕ) (hv : ∀ z, v z = a z.val) :
    (T.layout m).countMenu (fun b : Accepted
      (fun n u => (T.scheme m).check n u &&
        (ds.flatMap (fun d => (qs d).pairs)).all (fun p => p.check u))
      (groupBudget m K) => sizes b.val) (fun b => target b.val) v =
      Nat.card {g : (T.layout m).Assignment // ∀ d ∈ ds, ∀ x i,
        ((qs d).label.symm (Clause.readLabel g (qs d).whole x)).val i =
          ((qs d).bit i).symm (Clause.readLabel g ((qs d).part i)
            (fun a => x ⟨a.val,(qs d).sub i a.property⟩))} := by
  rw [T.count_forbidden _ v hv]
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro g
  constructor
  · intro h d hd
    exact ((qs d).valid_iff g).mp fun p hp => h p (List.mem_flatMap.mpr ⟨d,hd,hp⟩)
  · intro h p hp
    obtain ⟨d,hd,hdp⟩ := List.mem_flatMap.mp hp
    exact ((qs d).valid_iff g).mpr (h d hd) p hdp

end GraphCounts.Decode.Row.Tables
