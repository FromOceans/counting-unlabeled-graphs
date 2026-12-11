import GraphCounts.MatrixRows

/-! Matrix tests for one block of cells, with different row counts per cell. -/
namespace GraphCounts.Decode.Row
open Finset Mark
variable {k m r : ℕ} {R : Fin k → Shape} {n : Fin k → ℕ} {u : Target k}

theorem block_partition (hm : m ≤ r) (S : Finset ℕ) (s : Finset (Fin k))
    (rows : Finset ℕ) (hR : R ∈ u.families n)
    (valid : ∀ x : ℕ → Fin m, code (labelAt hm) S x ∈ rows)
    (enc : ∀ i ∈ s, ∃ x : Fin (lists R i).length → ℕ → Fin m,
      ∀ z, (lists R i).get z = code (labelAt hm) S (x z))
    (total : ∑ i ∈ s, u.cycles i = rows.card)
    (width : ∀ i ∈ s, ∀ j ∈ s,
      2*(S.card+1)*(u.cycles i*u.cycles j+1) ≤ denominator r)
    (test : ∀ i ∈ s, ∀ j ∈ s, u.matrix i j /
      floorProduct (fun a => (searchBand r m a).1) S = if i = j then u.cycles i else 0) :
    (∀ i ∈ s, (R i).Nodup) ∧
    (↑s : Set (Fin k)).PairwiseDisjoint (fun i => (R i).toFinset) ∧
    s.biUnion (fun i => (R i).toFinset) = rows := by
  classical
  have hu := ((u.family_iff R).mp hR).2
  let I := fun i => (univ : Finset (Fin (lists R i).length))
  have hc (i) : (I i).card = u.cycles i :=
    (card_univ.trans (Fintype.card_fin _)).trans (hu.1 i)
  have repr (i) (hi : i ∈ s) : ∃ x : Fin (lists R i).length → ℕ → Fin m,
      (encoded (labelAt hm) S (I i) x).Perm (lists R i) := by
    obtain ⟨x,hx⟩ := enc i hi
    refine ⟨x,?_⟩
    unfold encoded
    rw [← funext hx]
    exact indexed_perm _
  have hw (i) (hi : i ∈ s) (j) (hj : j ∈ s) :
      2*(S.card+1)*((I i).card*(I j).card+1) ≤ denominator r := by
    rw [hc,hc]
    exact width i hi j hj
  have nd (i) (hi : i ∈ s) : (R i).Nodup := by
    obtain ⟨x,hx⟩ := repr i hi
    have e := test i hi i hi
    rw [if_pos rfl,← hc,← hu.2.2 i i] at e
    have h := self_iff (label_narrow hm) (label_prime hm) (label_injective hm)
      S (I i) x (hw i hi i hi)
    rw [gcd_perm hx,G_symm,gcd_perm hx] at h
    have hl := hx.nodup_iff.mp (h.mpr e)
    simpa [lists] using (Multiset.coe_nodup.mpr hl)
  have hd : (↑s : Set (Fin k)).PairwiseDisjoint (fun i => (R i).toFinset) := by
    intro i hi j hj ne
    obtain ⟨x,hx⟩ := repr i hi
    obtain ⟨y,hy⟩ := repr j hj
    have e := test i hi j hj
    rw [if_neg ne,← hu.2.2 i j] at e
    have h := disjoint_iff (label_narrow hm) S (I i) (I j) x y
      (label_prime hm) (label_injective hm) (hw i hi j hj)
    rw [gcd_perm hx,G_symm,gcd_perm hy,G_symm] at h
    apply disjoint_left.mpr
    intro a ha hb
    exact disjoint_left.mp (h.mpr e)
      (List.mem_toFinset.mpr (hx.mem_iff.mpr (by simpa [lists] using ha)))
      (List.mem_toFinset.mpr (hy.mem_iff.mpr (by simpa [lists] using hb)))
  refine ⟨nd,hd,eq_of_subset_of_card_le ?_ ?_⟩
  · intro a ha
    obtain ⟨i,hi,h⟩ := mem_biUnion.mp ha
    obtain ⟨x,hx⟩ := repr i hi
    have he := hx.mem_iff.mpr (show a ∈ lists R i by simpa [lists] using h)
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp he
    exact valid _
  · rw [card_biUnion hd,← total]
    apply le_of_eq
    apply sum_congr rfl
    intro i hi
    rw [Multiset.toFinset_card_of_nodup (nd i hi)]
    simpa [lists] using (hu.1 i).symm

end GraphCounts.Decode.Row
