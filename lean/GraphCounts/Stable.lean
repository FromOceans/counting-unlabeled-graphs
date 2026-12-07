import GraphCounts.Cycles
namespace GraphCounts
noncomputable section
open Finset
variable {n : ℕ}

theorem two_choose (n : ℕ) : 2 * n.choose 2 + n = n*n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    nlinarith

/-- A fixed edge either has two fixed endpoints or is a transposed pair. -/
theorem stable_bounds (p : PermN n) :
    (stays p).card.choose 2 ≤ (stable p).card ∧
    (stable p).card ≤ (stays p).card.choose 2 + (moved p).card := by
  let val : Edge n ↪ Finset (Fin n) := ⟨Subtype.val, Subtype.val_injective⟩
  let A := (stable p).map val
  let B := (stays p).powersetCard 2
  let C := (moved p).image (fun x => ({x,p x} : Finset (Fin n)))
  have ca : A.card = (stable p).card := card_map _
  have cb : B.card = (stays p).card.choose 2 := card_powersetCard _ _
  have lower : B ⊆ A := by
    intro s hs
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp hs
    apply mem_map.mpr
    refine ⟨⟨s,hc⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩
    apply Subtype.ext
    change s.map p.toEmbedding = s
    have hf (x) (h : x ∈ s) : p x = x := (mem_filter.mp (hs h)).2
    ext y
    rw [mem_map]
    constructor
    · rintro ⟨x,hx,rfl⟩
      change p x ∈ s
      rwa [hf x hx]
    · intro hy
      exact ⟨y,hy,hf y hy⟩
  have upper : A ⊆ B ∪ C := by
    intro s hs
    obtain ⟨e,he,rfl⟩ := mem_map.mp hs
    have hfix := (mem_filter.mp he).2
    change e.val ∈ B ∪ C
    by_cases h : e.val ⊆ stays p
    · exact mem_union_left _ (mem_powersetCard.mpr ⟨h,e.property⟩)
    · apply mem_union_right
      obtain ⟨x,hx,hn⟩ := Finset.not_subset.mp h
      have hne : p x ≠ x := by simpa [stays] using hn
      have hpx : p x ∈ e.val := by
        have he' : (move p e).val = e.val := congrArg Subtype.val hfix
        rw [← he']
        exact mem_map.mpr ⟨x,hx,rfl⟩
      apply mem_image.mpr
      refine ⟨x,by simp [moved,hne],eq_of_subset_of_card_le ?_ ?_⟩
      · exact insert_subset hx (singleton_subset_iff.mpr hpx)
      · rw [e.property]
        simp [hne.symm]
  rw [← ca, ← cb]
  exact ⟨card_le_card lower, (card_le_card upper).trans
    ((card_union_le B C).trans (Nat.add_le_add_left card_image_le _))⟩

theorem fixed_arithmetic (p : PermN n) :
    n.choose 2 ≤ (stable p).card + n * (moved p).card ∧
    (stable p).card + n * (moved p).card ≤ n.choose 2 + (moved p).card^2 + 2*(moved p).card ∧
    2*(stable p).card + n * (moved p).card ≤ n*n + 2*n := by
  obtain ⟨hl,hu⟩ := stable_bounds p
  have he := moving_split p
  have h1 := two_choose n
  have h2 := two_choose (stays p).card
  have a := congrArg (fun j => j * (stays p).card) he
  have b := congrArg (fun j => j * (moved p).card) he
  have c := congrArg (fun j => j * n) he
  dsimp only at a b c
  refine ⟨?_,?_,?_⟩ <;> nlinarith

end
end GraphCounts
