import GraphCounts.PrimeCodeBall

/-! A maximum separated family covers the cube at radius r. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset Decode
open scoped Classical
noncomputable section


def Spaced (C : Finset (Finset ℕ)) (r : ℕ) :=
  ∀ X ∈ C, ∀ Y ∈ C, X ≠ Y → r < (symmDiff X Y).card

theorem pack_code {T : Finset ℕ} {r : ℕ} (h : 5*r ≤ T.card) :
    ∃ C ⊆ T.powerset, Spaced C r ∧ C.card = 2^r := by
  let S := T.powerset.powerset.filter fun C => Spaced C r
  have empty : ∅ ∈ S := by simp [S,Spaced]
  obtain ⟨C,c,top⟩ := exists_max_image S Finset.card ⟨_,empty⟩
  obtain ⟨s,a⟩ := mem_filter.mp c
  have u := mem_powerset.mp s
  let B := changesAtMost T r
  have v : T.powerset ⊆ (C ×ˢ B).image (fun z => symmDiff z.1 z.2) := by
    intro X hx
    have l : ∃ Y ∈ C, (symmDiff Y X).card ≤ r := by
      by_contra! k
      have ne : X ∉ C := by
        intro x
        have b := k X x
        rw [symmDiff_self] at b
        exact Nat.not_lt_zero _ b
      have t : insert X C ∈ S := by
        refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hx u),?_⟩
        intro Y y Z z yz
        rcases mem_insert.mp y with rfl|p <;> rcases mem_insert.mp z with q|q
        · exact (yz q.symm).elim
        · rw [symmDiff_comm]; exact k _ q
        · rw [q]; exact k _ p
        · exact a _ p _ q yz
      have d := top _ t
      rw [card_insert_of_notMem ne] at d
      omega
    obtain ⟨Y,y,f⟩ := l
    have q : symmDiff Y X ⊆ T := symmDiff_subset_union.trans
      (union_subset (mem_powerset.mp (u y)) (mem_powerset.mp hx))
    exact mem_image.mpr ⟨(Y,symmDiff Y X),mem_product.mpr
      ⟨y,mem_filter.mpr ⟨mem_powerset.mpr q,f⟩⟩,symmDiff_symmDiff_cancel_left _ _⟩
  have b := (card_le_card v).trans card_image_le
  rw [card_powerset,card_product] at b
  have pos : 0 < B.card := card_pos.mpr ⟨∅,by simp [B,changesAtMost]⟩
  obtain ⟨D,d,g⟩ := exists_subset_card_eq (Nat.le_of_mul_le_mul_right
    ((ball_bound h).trans b) pos)
  exact ⟨D,d.trans u,fun _ x _ y => a _ (d x) _ (d y),g⟩

end
end GraphCounts.BitLayer.OnePass.Cut
