import GraphCounts.ClausePairs

/-! Compile clauses over named finite tables to the concrete numbered layout.
Every use of a table reads the same decoded function. -/
namespace GraphCounts.Decode.Row.Colored
open Finset Tables
variable {J : Type} [Fintype J] (C : J → Type) [∀ j, Fintype (C j)]
variable {K : ℕ} (S : J → Finset ℕ) (bound : ∀ j, S j ⊆ range K)
variable {m : ℕ} [NeZero m]

theorem schema_eq (j : J) : (tables C S bound).schema (Fintype.equivFin J j) = S j := by
  simp [tables]

def castRow {U V : Finset ℕ} (e : U = V) (x : ↥V → Fin m) (a : ↥U) :=
  x ⟨a.val,e ▸ a.property⟩

noncomputable def decode (g : ((tables C S bound).layout m).Assignment)
    (j : J) (x : ↥(S j) → Fin m) : C j :=
  (groupEquiv C S bound j).symm (Clause.readLabel g (Fintype.equivFin J j)
    (castRow (schema_eq C S bound j) x))

theorem decode_bijective : Function.Bijective (decode C S bound (m := m)) := by
  let T := tables C S bound
  let p := Fintype.equivFin J
  constructor
  · intro g g' e
    funext a z
    obtain ⟨j,rfl⟩ := p.surjective a
    obtain ⟨x,rfl⟩ := (rowEquiv m K (T.schema (p j))).surjective z
    have h := congrFun (congrFun e j) (castRow (schema_eq C S bound j).symm x)
    exact (groupEquiv C S bound j).symm.injective h
  · intro f
    let B (a : Fin (Fintype.card J)) :=
      ↥((T.layout m).rows a) → ↥((T.layout m).groups (some a))
    let source (j : J) : B (p j) := fun z =>
      groupEquiv C S bound j (f j (castRow (schema_eq C S bound j).symm
        ((rowEquiv m K (T.schema (p j))).symm z)))
    let reindex := Equiv.piCongr p (fun j => Equiv.refl (B (p j)))
      (W := fun j => B (p j)) (Z := B)
    refine ⟨reindex source,?_⟩
    funext j x
    unfold decode Clause.readLabel
    have he : reindex source (p j) = source j := Equiv.piCongr_apply_apply _ _ _ _
    rw [he]
    simp only [source,T,p,Equiv.symm_apply_apply]
    rfl

structure Spec (I : Type) where
  whole : J
  part : I → J
  sub : ∀ i, S (part i) ⊆ S whole
  allow : (I → Bool) → Prop
  label : {v // allow v} ≃ C whole
  bit : ∀ i, Bool ≃ C (part i)

namespace Spec
variable {C S} {I : Type} [Fintype I] (q : Spec C S I)

noncomputable def compile : Clause (tables C S bound) m I where
  whole := Fintype.equivFin J q.whole
  part i := Fintype.equivFin J (q.part i)
  sub i := by rw [schema_eq,schema_eq]; exact q.sub i
  allow := q.allow
  label := q.label.trans (groupEquiv C S bound _)
  bit i := (q.bit i).trans (groupEquiv C S bound _)

def holds (f : (j : J) → (↥(S j) → Fin m) → C j) :=
  ∀ x i, (q.label.symm (f q.whole x)).val i =
    (q.bit i).symm (f (q.part i) (fun a => x ⟨a.val,q.sub i a.property⟩))

theorem compile_iff (g : ((tables C S bound).layout m).Assignment) :
    (∀ p ∈ (q.compile bound (m := m)).pairs, p.valid g) ↔
      q.holds (decode C S bound g) := by
  rw [Clause.valid_iff]
  constructor
  · intro h x i
    exact h (castRow (schema_eq C S bound q.whole) x) i
  · intro h x i
    exact h (castRow (schema_eq C S bound q.whole).symm x) i

end Spec
open Mark.Joint

theorem count_specs [NeZero K] {D : Type} {I : D → Type} [∀ d, Fintype (I d)]
    (qs : (d : D) → Spec C S (I d)) (ds : List D) :
    let T := tables C S bound
    let ps := ds.flatMap fun d => ((qs d).compile bound (m := m)).pairs
    let test := fun n u => (T.scheme m).check n u && ps.all (fun p => p.check u)
    ∀ (v : ↥(menuQueries (fun b : Accepted test (groupBudget m K) => sizes b.val)) → ℕ),
      (∀ z, v z = a z.val) →
      (T.layout m).countMenu (fun b : Accepted test (groupBudget m K) => sizes b.val)
        (fun b => target b.val) v =
        Nat.card {f : (j : J) → (↥(S j) → Fin m) → C j // ∀ d ∈ ds, (qs d).holds f} := by
  intro T ps test v hv
  rw [T.count_forbidden ps v hv]
  apply Nat.card_congr
  apply Equiv.subtypeEquiv (Equiv.ofBijective _ (decode_bijective C S bound))
  intro g
  constructor
  · intro h d hd
    exact ((qs d).compile_iff bound g).mp fun p hp => h p (List.mem_flatMap.mpr ⟨d,hd,hp⟩)
  · intro h p hp
    obtain ⟨d,hd,mem⟩ := List.mem_flatMap.mp hp
    exact ((qs d).compile_iff bound g).mpr (h d hd) p mem

end GraphCounts.Decode.Row.Colored
