import GraphCounts.TargetBox

/-! Multiple relation partitions with fixed auxiliary cycle shapes. -/
namespace GraphCounts.Decode.Row
open Finset Mark
variable {k t : ℕ}

structure Layout (k t : ℕ) where
  block : Fin k → Option (Fin t)
  rows : Fin t → Finset ℕ
  aux : Fin k → Shape

namespace Layout
variable (d : Layout k t)

def groups (j : Option (Fin t)) := univ.filter (fun i => d.block i = j)

def Valid (R : Fin k → Shape) : Prop :=
  (∀ i ∈ d.groups none, R i = d.aux i) ∧
  ∀ j : Fin t, (∀ i ∈ d.groups (some j), (R i).Nodup) ∧
    (↑(d.groups (some j)) : Set (Fin k)).PairwiseDisjoint (fun i => (R i).toFinset) ∧
    (d.groups (some j)).biUnion (fun i => (R i).toFinset) = d.rows j

noncomputable def weight : Option (Fin t) → ℕ
  | none => ∏ i ∈ d.groups none, z (lists d.aux i)
  | some j => ∏ x ∈ d.rows j, x

theorem valid_weight (R : Fin k → Shape) (h : d.Valid R) :
    ∏ i, z (lists R i) = ∏ j, d.weight j := by
  rw [← prod_fiberwise univ d.block (fun i => z (lists R i))]
  apply prod_congr rfl
  intro j _
  cases j with
  | none =>
    apply prod_congr rfl
    intro i hi
    unfold lists
    rw [h.1 i hi]
  | some j =>
    obtain ⟨nd,disj,all⟩ := h.2 j
    exact partition_weight R _ _ nd disj all

abbrev Assignment := (j : Fin t) → ↥(d.rows j) → ↥(d.groups (some j))

def encode (g : d.Assignment) (i : Fin k) : Shape :=
  match d.block i with
  | none => d.aux i
  | some j => ((d.rows j).filter (fun x => ∃ h : x ∈ d.rows j,
      (g j ⟨x,h⟩).val = i)).val

theorem mem_encode (g : d.Assignment) (j : Fin t) (x : ↥(d.rows j))
    (i : Fin k) (hi : i ∈ d.groups (some j)) :
    x.val ∈ d.encode g i ↔ (g j x).val = i := by
  have e := (mem_filter.mp hi).2
  unfold encode
  rw [e]
  simp [x.property]

theorem encode_injective : Function.Injective d.encode := by
  intro g f e
  funext j x
  apply Subtype.ext
  have h := (d.mem_encode g j x _ (g j x).property).mpr rfl
  rw [e] at h
  exact ((d.mem_encode f j x _ (g j x).property).mp h).symm

theorem exists_encoding (R : Fin k → Shape) (h : d.Valid R) :
    ∃ g : d.Assignment, d.encode g = R := by
  classical
  have ex (j : Fin t) (x : ↥(d.rows j)) :
      ∃ i : ↥(d.groups (some j)), x.val ∈ R i.val := by
    obtain ⟨a,ha⟩ := x
    rw [← (h.2 j).2.2] at ha
    obtain ⟨i,hi,hx⟩ := mem_biUnion.mp ha
    exact ⟨⟨i,hi⟩,Multiset.mem_toFinset.mp hx⟩
  choose g hg using ex
  refine ⟨g,?_⟩
  funext i
  cases e : d.block i with
  | none =>
    unfold encode
    rw [e]
    exact (h.1 i (mem_filter.mpr ⟨mem_univ _,e⟩)).symm
  | some j =>
    have hi : i ∈ d.groups (some j) := mem_filter.mpr ⟨mem_univ _,e⟩
    unfold encode
    rw [e]
    apply (Multiset.Nodup.ext (Finset.nodup _) ((h.2 j).1 i hi)).mpr
    intro a
    rw [Finset.mem_val,mem_filter]
    constructor
    · rintro ⟨_,ha,he⟩
      rw [← he]
      exact hg j ⟨a,ha⟩
    · intro ha
      have hr : a ∈ d.rows j := by
        rw [← (h.2 j).2.2]
        exact mem_biUnion.mpr ⟨i,hi,Multiset.mem_toFinset.mpr ha⟩
      refine ⟨hr,hr,?_⟩
      by_contra ne
      exact disjoint_left.mp ((h.2 j).2.1 (g j ⟨a,hr⟩).property hi ne)
        (Multiset.mem_toFinset.mpr (hg j ⟨a,hr⟩)) (Multiset.mem_toFinset.mpr ha)

variable (n : Fin k → ℕ) (u : Target k)

def Fits (g : d.Assignment) :=
  (∀ i, Positive (d.encode g i) ∧ (d.encode g i).sum = n i) ∧
    u.realizes (lists (d.encode g))

theorem count_relations (cover : ∀ R ∈ u.families n, d.Valid R)
    (v : ↥(tupleQueries n) → ℕ) (hv : ∀ q, v q = a q.val) :
    u.recoverFamilies n (∏ j, d.weight j) v =
      Nat.card {g : d.Assignment // d.Fits n u g} := by
  let f : {g : d.Assignment // d.Fits n u g} → ↥(u.families n) :=
    fun g => ⟨d.encode g.val,(u.family_iff _).mpr g.property⟩
  have bij : Function.Bijective f := by
    constructor
    · intro g a e
      exact Subtype.ext (d.encode_injective (congrArg Subtype.val e))
    · intro R
      obtain ⟨g,hg⟩ := d.exists_encoding R.val (cover _ R.property)
      have h : d.Fits n u g := by
        apply (u.family_iff _).mp
        rw [hg]
        exact R.property
      exact ⟨⟨g,h⟩,Subtype.ext hg⟩
  rw [Nat.card_congr (Equiv.ofBijective f bij),Nat.card_eq_fintype_card,Fintype.card_coe]
  exact u.recoverFamilies_correct n _ (fun R h => d.valid_weight R (cover R h)) v hv

end Layout
end GraphCounts.Decode.Row
