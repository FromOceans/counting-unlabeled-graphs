import GraphCounts.PrimeTreePromise

/-! A balanced subtree for the counting measure on prime products. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset
open scoped Classical
variable {w k W n m : ℕ} {I : Axes k} {s t : Contraction w}

theorem grid_union_bound (I : Axes k) (P J : List ℕ) :
    (sideGrid I (P++J)).card ≤ (sideGrid I P).card + (sideGrid I J).card := by
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro x hx
  obtain ⟨u,v⟩ := mem_filter.mp hx
  exact mem_union.mpr ((List.mem_append.mp v).imp
    (fun h => mem_filter.mpr ⟨u,h⟩) (fun h => mem_filter.mpr ⟨u,h⟩))

theorem grid_subtree (g : PrimeBox I W) (a : 2 ≤ (vertices I).card)
    (h : (vertices I).card ≤ 3*(sideGrid I (leaves t)).card) :
    ∃ s, Subtree s t ∧ (vertices I).card ≤ 3*(sideGrid I (leaves s)).card ∧
      3*(sideGrid I (leaves s)).card ≤ 2*(vertices I).card := by
  induction t with
  | input i tab =>
    have b := grid_step g [] i
    have z : (sideGrid I []).card = 0 := by simp [sideGrid]
    rw [z,List.nil_append] at b
    exact ⟨_,.root _,h,by rw [leaves]; omega⟩
  | join l r gate il ir =>
    by_cases e : 3*(sideGrid I (leaves (.join l r gate))).card ≤ 2*(vertices I).card
    · exact ⟨_,.root _,h,e⟩
    have b := grid_union_bound I (leaves l) (leaves r)
    rw [leaves] at e
    by_cases y : (vertices I).card ≤ 3*(sideGrid I (leaves l)).card
    · obtain ⟨s,c,u,v⟩ := il y
      exact ⟨s,.left _ _ c,u,v⟩
    · obtain ⟨s,c,u,v⟩ := ir (by omega)
      exact ⟨s,.right _ _ c,u,v⟩

def SubtreeLimit (n : ℕ) (t : Contraction w) (b : ℕ) :=
  ∀ s, Subtree s t → (flat n (leaves s) (outside s t)).rank ≤ b

theorem tree_grid_bound {b : ℕ} (g : PrimeBox I W) (a : 2 ≤ (vertices I).card)
    (l : 2*m*W ≤ n) (z : 9*m*axisSum I < (vertices I).card)
    (h : ∀ x ∈ vertices I, labelProd x ∈ leaves t) (one : 1 ∈ leaves t)
    (lim : SubtreeLimit n t b) :
    2^m ≤ b := by
  have full : sideGrid I (leaves t) = vertices I := filter_true_of_mem h
  obtain ⟨s,c,b,d⟩ := grid_subtree (t := t) g a (by rw [full]; omega)
  have cover (i) (hi : i ∈ leaves t) : i ∈ leaves s ++ outside s t := by
    by_cases e : i ∈ leaves s
    · exact List.mem_append.mpr (.inl e)
    · exact List.mem_append.mpr (.inr ((outside_iff i).mpr ⟨hi,e⟩))
  have sep : (leaves s).Disjoint (outside s t) :=
    fun i x y => ((outside_iff i).mp y).2 x
  have q : sideGrid I (leaves s ++ outside s t) = vertices I :=
    filter_true_of_mem fun x hx => cover _ (h x hx)
  have f := grid_union_bound I (leaves s) (outside s t)
  rw [q] at f
  exact (grid_cut g sep (cover 1 one) (fun x hx => cover _ (h x hx)) b
    (by omega) l z).trans (lim s c)

end GraphCounts.BitLayer.OnePass.Cut
