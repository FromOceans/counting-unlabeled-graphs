import GraphCounts.RowIntervals

/-! From tests on the gcd matrix to a partition of the row universe. -/
namespace GraphCounts.Decode.Row
open Finset Mark
variable {ι α β : Type} [DecidableEq ι] [DecidableEq α]
variable {p : ι × α → ℕ} {lo : ι → ℕ} {D k : ℕ}
variable (w : Narrow p lo D) (pr : ∀ z, (p z).Prime) (inj : Function.Injective p)
include w pr inj

theorem self_iff (S : Finset ι) (L : Finset β) (x : β → ι → α)
    (width : 2*(S.card+1)*(L.card*L.card+1) ≤ D) :
    (encoded p S L x).Nodup ↔
      G (encoded p S L x) (encoded p S L x) / floorProduct lo S = L.card := by
  classical
  have h := narrow_agreement w S S L L x x pr inj (by simpa using width)
  simp only [inter_self] at h
  let pairs := (L ×ˢ L).filter (fun z => ∀ i ∈ S, x z.1 i = x z.2 i)
  have sub : L.diag ⊆ pairs := by
    rintro ⟨a,b⟩ hab
    obtain ⟨ha,e⟩ := mem_diag.mp hab
    change a = b at e
    subst b
    exact mem_filter.mpr ⟨mem_product.mpr ⟨ha,ha⟩,fun _ _ => rfl⟩
  rw [h,encoded,List.nodup_map_iff_inj_on L.nodup_toList]
  simp only [Finset.mem_toList]
  change _ ↔ pairs.card = L.card
  constructor
  · intro hd
    suffices pairs = L.diag by rw [this,diag_card]
    apply Subset.antisymm _ sub
    rintro ⟨a,b⟩ hab
    obtain ⟨hm,he⟩ := mem_filter.mp hab
    obtain ⟨ha,hb⟩ := mem_product.mp hm
    exact mem_diag.mpr ⟨ha,hd a ha b hb ((code_eq_iff p pr inj S _ _).mpr he)⟩
  · intro hc a ha b hb e
    have eq := eq_of_subset_of_card_le sub (by rw [diag_card,hc])
    have hm : (a,b) ∈ pairs := mem_filter.mpr
      ⟨mem_product.mpr ⟨ha,hb⟩,(code_eq_iff p pr inj S _ _).mp e⟩
    rw [← eq] at hm
    exact (mem_diag.mp hm).2

/-- The universe is supplied as a set of valid codes. No coverage or
disjointness assumption is needed beyond the numerical tests. -/
theorem partition_of_tests (S : Finset ι) (s : Finset (Fin k)) (rows : Finset ℕ)
    (L : Fin k → Finset β) (x : Fin k → β → ι → α)
    (valid : ∀ i ∈ s, ∀ a ∈ L i, code p S (x i a) ∈ rows)
    (total : ∑ i ∈ s, (L i).card = rows.card)
    (width : ∀ i ∈ s, ∀ j ∈ s, 2*(S.card+1)*((L i).card*(L j).card+1) ≤ D)
    (test : ∀ i ∈ s, ∀ j ∈ s,
      G (encoded p S (L i) (x i)) (encoded p S (L j) (x j)) / floorProduct lo S =
        if i = j then (L i).card else 0) :
    let f := fun i => encoded p S (L i) (x i)
    (∀ i ∈ s, (f i).Nodup) ∧
    (s : Set (Fin k)).PairwiseDisjoint (fun i => (f i).toFinset) ∧
    s.biUnion (fun i => (f i).toFinset) = rows := by
  let f := fun i => encoded p S (L i) (x i)
  have nd (i) (hi : i ∈ s) : (f i).Nodup :=
    (self_iff w pr inj S _ _ (width i hi i hi)).mpr (by simpa using test i hi i hi)
  have disj : (s : Set (Fin k)).PairwiseDisjoint (fun i => (f i).toFinset) := by
    intro i hi j hj ne
    exact (disjoint_iff w S _ _ _ _ pr inj (width i hi j hj)).mpr
      (by simpa [ne] using test i hi j hj)
  refine ⟨nd,disj,eq_of_subset_of_card_le ?_ ?_⟩
  · intro z hz
    obtain ⟨i,hi,hz⟩ := mem_biUnion.mp hz
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hz)
    exact valid i hi a (Finset.mem_toList.mp ha)
  · rw [card_biUnion disj,← total]
    apply le_of_eq
    apply sum_congr rfl
    intro i hi
    rw [List.toFinset_card_of_nodup (nd i hi)]
    simp [f,encoded]

theorem weight_of_tests (S : Finset ι) (s : Finset (Fin k)) (rows : Finset ℕ)
    (L : Fin k → Finset β) (x : Fin k → β → ι → α)
    (valid : ∀ i ∈ s, ∀ a ∈ L i, code p S (x i a) ∈ rows)
    (total : ∑ i ∈ s, (L i).card = rows.card)
    (width : ∀ i ∈ s, ∀ j ∈ s, 2*(S.card+1)*((L i).card*(L j).card+1) ≤ D)
    (test : ∀ i ∈ s, ∀ j ∈ s,
      G (encoded p S (L i) (x i)) (encoded p S (L j) (x j)) / floorProduct lo S =
        if i = j then (L i).card else 0) :
    ∏ i ∈ s, z (encoded p S (L i) (x i)) = ∏ a ∈ rows, a := by
  obtain ⟨nd,disj,cover⟩ := partition_of_tests w pr inj S s rows L x valid total width test
  rw [← cover,prod_biUnion disj]
  apply prod_congr rfl
  intro i hi
  rw [z_nodup (nd i hi)]
  exact ((List.prod_toFinset id (nd i hi)).trans (by rw [List.map_id_fun]; rfl)).symm

end GraphCounts.Decode.Row

namespace GraphCounts.Decode.Row
open Finset
variable {k : ℕ} (rows : Finset ℕ)

/-- A cell label for each valid code, represented by its fibers. -/
def Cells (k : ℕ) (rows : Finset ℕ) :=
  {f : Fin k → Finset ℕ // (Set.univ : Set (Fin k)).PairwiseDisjoint f ∧
    univ.biUnion f = rows}

theorem unique_cell (f : Cells k rows) (a : ↥rows) :
    ∃! i, a.val ∈ f.val i := by
  obtain ⟨a,h⟩ := a
  rw [← f.property.2] at h
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp h
  refine ⟨i,hi,?_⟩
  intro j hj
  by_contra ne
  exact disjoint_left.mp (f.property.1 (Set.mem_univ j) (Set.mem_univ i) ne) hj hi

noncomputable def label (f : Cells k rows) (a : ↥rows) :=
  Classical.choose (unique_cell rows f a).exists

theorem label_iff (f : Cells k rows) (a : ↥rows) (i : Fin k) :
    label rows f a = i ↔ a.val ∈ f.val i := by
  have h : a.val ∈ f.val (label rows f a) :=
    Classical.choose_spec (unique_cell rows f a).exists
  exact ⟨fun e => e ▸ h,fun hi => (unique_cell rows f a).unique h hi⟩

def fibers (g : ↥rows → Fin k) : Cells k rows := by
  refine ⟨fun i => rows.attach.filter (fun a => g a = i) |>.image Subtype.val,?_,?_⟩
  · intro i _ j _ ne
    apply disjoint_left.mpr
    intro a ha hb
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    obtain ⟨y,hy,e⟩ := mem_image.mp hb
    obtain rfl := Subtype.ext e
    exact ne ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2)
  · ext a
    constructor
    · intro ha
      obtain ⟨i,_,hi⟩ := mem_biUnion.mp ha
      obtain ⟨x,_,rfl⟩ := mem_image.mp hi
      exact x.property
    · intro ha
      let x : ↥rows := ⟨a,ha⟩
      exact mem_biUnion.mpr ⟨g x,mem_univ _,mem_image.mpr
        ⟨x,mem_filter.mpr ⟨mem_attach _ _,rfl⟩,rfl⟩⟩

noncomputable def cellsEquiv (k : ℕ) : Cells k rows ≃ (↥rows → Fin k) where
  toFun := label rows
  invFun := fibers rows
  left_inv f := by
    apply Subtype.ext
    funext i
    ext a
    constructor
    · intro ha
      obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
      exact (label_iff rows f x i).mp (mem_filter.mp hx).2
    · intro ha
      have hr : a ∈ rows := by
        rw [← f.property.2]
        exact mem_biUnion.mpr ⟨i,mem_univ _,ha⟩
      exact mem_image.mpr ⟨⟨a,hr⟩,mem_filter.mpr
        ⟨mem_attach _ _,(label_iff rows f ⟨a,hr⟩ i).mpr ha⟩,rfl⟩
  right_inv g := by
    funext a
    exact (label_iff rows (fibers rows g) a (g a)).mpr
      (mem_image.mpr ⟨a,mem_filter.mpr ⟨mem_attach _ _,rfl⟩,rfl⟩)

end GraphCounts.Decode.Row
