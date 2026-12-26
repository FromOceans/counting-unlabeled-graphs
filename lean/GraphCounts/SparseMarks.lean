import GraphCounts.SparseVariation

namespace GraphCounts.BitLayer.Sparse.Frame
open Finset
variable (F : Frame) (D : ℕ)

def marks := insert 0 (((range (D+1)).image F.lo) ∪ ((range (D+1)).image F.hi))
def steps (h : ℕ) := ((F.marks D).filter (· < h)).card

theorem steps_le (h : ℕ) : F.steps D h ≤ 2*(D+1)+1 := by
  apply (card_filter_le _ _).trans
  apply (card_insert_le _ _).trans
  apply Nat.add_le_add_right
  rw [two_mul]
  exact (card_union_le _ _).trans (Nat.add_le_add
    (card_image_le.trans_eq (card_range _)) (card_image_le.trans_eq (card_range _)))

theorem prior_mem (h : ℕ) : F.prior D h ∈ F.marks D := by
  unfold prior
  obtain ⟨i,hi,e⟩ := exists_mem_eq_sup (range (D+1)) ⟨0,mem_range.mpr (by omega)⟩
    (fun i => max (if F.lo i < h then F.lo i else 0) (if F.hi i < h then F.hi i else 0))
  have z : 0 ∈ F.marks D := mem_insert_self _ _
  have x : F.lo i ∈ F.marks D :=
    mem_insert_of_mem (mem_union_left _ (mem_image_of_mem _ hi))
  have y : F.hi i ∈ F.marks D :=
    mem_insert_of_mem (mem_union_right _ (mem_image_of_mem _ hi))
  rw [e]
  rcases max_choice (if F.lo i < h then F.lo i else 0) (if F.hi i < h then F.hi i else 0) with w|w <;> rw [w] <;> split <;> assumption

theorem steps_lt (h : ℕ) : F.steps D (F.prior D (h+1)) < F.steps D (h+1) := by
  have l := F.prior_lt D h
  apply card_lt_card
  constructor
  · intro i hi
    obtain ⟨a,b⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨a,b.trans l⟩
  · intro e
    have t := e (mem_filter.mpr ⟨F.prior_mem D (h+1),l⟩)
    exact (lt_irrefl _) (mem_filter.mp t).2

end GraphCounts.BitLayer.Sparse.Frame
