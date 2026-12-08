import GraphCounts.CellCounting
import GraphCounts.TupleBounds

/-! Count each assignment once across a finite menu of size and statistic targets. -/
namespace GraphCounts.Decode.Row
open Finset Mark
variable {k : ℕ} {ι : Type} [Fintype ι] (rows : Finset ℕ)
variable (n : ι → Fin k → ℕ) (u : ι → Target k)

theorem matches_unique {a b : Fin k → ℕ} {s t : Target k} {g : ↥rows → Fin k}
    (hs : Matches rows a s g) (ht : Matches rows b t g) : a = b ∧ s = t := by
  have he : a = b := funext fun i => (hs.1 i).2.symm.trans (ht.1 i).2
  have hc : s.cycles = t.cycles := funext fun i => (hs.2.1 i).symm.trans (ht.2.1 i)
  have hf : s.fixed = t.fixed := funext fun i => (hs.2.2.1 i).symm.trans (ht.2.2.1 i)
  have hm : s.matrix = t.matrix := funext fun i => funext fun j =>
    (hs.2.2.2 i j).symm.trans (ht.2.2.2 i j)
  exact ⟨he,by cases s; cases t; simp_all⟩

def menuQueries := univ.biUnion fun i => tupleQueries (n i)

def restrictAnswers (v : ↥(menuQueries n) → ℕ) (i : ι) (q : ↥(tupleQueries (n i))) :=
  v ⟨q.val,mem_biUnion.mpr ⟨i,mem_univ _,q.property⟩⟩

def countMenu (v : ↥(menuQueries n) → ℕ) :=
  ∑ i, (u i).recoverFamilies (n i) (∏ x ∈ rows, x) (restrictAnswers n v i)

theorem countMenu_correct
    (distinct : Function.Injective (fun i => (n i,u i)))
    (cover : ∀ i, ∀ R ∈ (u i).families (n i), Partitions rows R)
    (v : ↥(menuQueries n) → ℕ) (hv : ∀ q, v q = a q.val) :
    countMenu rows n u v =
      Nat.card {g : ↥rows → Fin k // ∃ i, Matches rows (n i) (u i) g} := by
  classical
  let cells := fun i => (univ : Finset (↥rows → Fin k)).filter (Matches rows (n i) (u i))
  have disj : (↑(univ : Finset ι) : Set ι).PairwiseDisjoint cells := by
    intro i _ j _ ne
    apply disjoint_left.mpr
    intro g hi hj
    obtain ⟨e,f⟩ := matches_unique rows (mem_filter.mp hi).2 (mem_filter.mp hj).2
    exact ne (distinct (Prod.ext e f))
  have eq : (univ : Finset (↥rows → Fin k)).filter
      (fun g => ∃ i, Matches rows (n i) (u i) g) = univ.biUnion cells := by
    ext g
    simp [cells]
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype,eq,card_biUnion disj]
  apply sum_congr rfl
  intro i _
  have h : ∀ q, restrictAnswers n v i q = a q.val := fun q => hv ⟨q.val,
    mem_biUnion.mpr ⟨i,mem_univ _,q.property⟩⟩
  rw [count_assignments rows (n i) (u i) (cover i) _ h,
    Nat.card_eq_fintype_card,Fintype.card_subtype]

open Mark.Joint

theorem poly_mono {f : ℕ → ℕ} (hf : NatPolynomial f) : Monotone f := by
  induction hf with
  | const => exact monotone_const
  | var => exact monotone_id
  | add _ _ a b => exact fun _ _ h => Nat.add_le_add (a h) (b h)
  | mul _ _ a b => exact fun _ _ h => Nat.mul_le_mul (a h) (b h)

/-- The bound does not multiply by the number of targets. Each graph
index appears at most once in the union. -/
theorem menu_subset {r : ℕ} (bound : ∀ i, totalSize (n i) ≤ r) :
    menuQueries n ⊆ range (tupleBound k r + 1) := by
  intro q hq
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hq
  exact mem_range.mpr (Nat.lt_succ_of_le ((tupleQuery_le (n i) hi).trans
    (poly_mono (tupleBound_poly k) (bound i))))

theorem menu_card {r : ℕ} (bound : ∀ i, totalSize (n i) ≤ r) :
    (menuQueries n).card ≤ tupleBound k r + 1 := by
  simpa using card_le_card (menu_subset n bound)

end GraphCounts.Decode.Row
