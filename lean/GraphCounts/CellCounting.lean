import GraphCounts.ComputedRows

/-! Transfer exact shape counts to assignments of a single partition. -/
namespace GraphCounts.Decode.Row
open Finset Mark
variable {k : ℕ} (rows : Finset ℕ)

def Partitions (R : Fin k → Shape) : Prop :=
  (∀ i, (R i).Nodup) ∧
  (Set.univ : Set (Fin k)).PairwiseDisjoint (fun i => (R i).toFinset) ∧
  univ.biUnion (fun i => (R i).toFinset) = rows

def cellShapes (f : Cells k rows) (i : Fin k) : Shape := (f.val i).val

theorem cell_partition (f : Cells k rows) : Partitions rows (cellShapes rows f) := by
  unfold Partitions cellShapes
  simpa only [Finset.val_toFinset] using
    And.intro (fun i => (f.val i).nodup) f.property

def asCells (R : Fin k → Shape) (h : Partitions rows R) : Cells k rows :=
  ⟨fun i => (R i).toFinset,h.2⟩

theorem shapes_asCells (R : Fin k → Shape) (h : Partitions rows R) :
    cellShapes rows (asCells rows R h) = R := by
  funext i
  exact Multiset.dedup_eq_self.mpr (h.1 i)

variable (n : Fin k → ℕ) (u : Target k)

def assignmentShapes (g : ↥rows → Fin k) := cellShapes rows (fibers rows g)

def Matches (g : ↥rows → Fin k) : Prop :=
  (∀ i, Positive (assignmentShapes rows g i) ∧ (assignmentShapes rows g i).sum = n i) ∧
  u.realizes (lists (assignmentShapes rows g))

theorem assignment_injective : Function.Injective (assignmentShapes (k := k) rows) := by
  intro g h e
  apply (cellsEquiv rows k).symm.injective
  apply Subtype.ext
  funext i
  exact Finset.val_injective (congrFun e i)

variable (cover : ∀ R ∈ u.families n, Partitions rows R)
include cover

noncomputable def matchingEquiv :
    {g : ↥rows → Fin k // Matches rows n u g} ≃ ↥(u.families n) := by
  let f : {g : ↥rows → Fin k // Matches rows n u g} → ↥(u.families n) :=
    fun g => ⟨assignmentShapes rows g.val,(u.family_iff _).mpr g.property⟩
  apply Equiv.ofBijective f
  constructor
  · intro g h e
    exact Subtype.ext (assignment_injective rows (congrArg Subtype.val e))
  · intro R
    let c := asCells rows R.val (cover R.val R.property)
    let g := cellsEquiv rows k c
    have e : assignmentShapes rows g = R.val := by
      change cellShapes rows ((cellsEquiv rows k).symm (cellsEquiv rows k c)) = _
      rw [Equiv.symm_apply_apply]
      exact shapes_asCells rows _ _
    have hm : Matches rows n u g := by
      apply (u.family_iff _).mp
      rw [e]
      exact R.property
    exact ⟨⟨g,hm⟩,Subtype.ext e⟩

theorem count_assignments (v : ↥(tupleQueries n) → ℕ) (hv : ∀ i, v i = a i.val) :
    u.recoverFamilies n (∏ x ∈ rows, x) v =
      Nat.card {g : ↥rows → Fin k // Matches rows n u g} := by
  rw [Nat.card_congr (matchingEquiv rows n u cover),Nat.card_eq_fintype_card,
    Fintype.card_coe]
  apply u.recoverFamilies_correct n _ _ v hv
  intro R hR
  obtain ⟨nd,disj,all⟩ := cover R hR
  exact partition_weight R univ rows (fun i _ => nd i) (by simpa using disj) all

end GraphCounts.Decode.Row
