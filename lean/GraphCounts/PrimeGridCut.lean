import GraphCounts.PrimeGridFiber

/-! Count paths from the left to the right side by a crossing step.
The argument applies to any bipartition of the length alphabet. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset
open scoped Classical
variable {k n W m : ℕ} {I : Axes k} {P J : List ℕ}

def sideGrid (I : Axes k) (P : List ℕ) :=
  (vertices I).filter fun x => labelProd x ∈ P

theorem cross_cover (d : P.Disjoint J) (h : ∀ x ∈ vertices I, labelProd x ∈ P ++ J) :
    sideGrid I P ×ˢ sideGrid I J ⊆ univ.biUnion (changes I P J) := by
  intro z hz
  obtain ⟨u,v⟩ := mem_product.mp hz
  obtain ⟨a,b⟩ := mem_filter.mp u
  obtain ⟨c,f⟩ := mem_filter.mp v
  by_contra none
  have stay (r : ℕ) (hr : r ≤ k) : labelProd (hybrid r z.1 z.2) ∈ P := by
    induction r with
    | zero => simpa [hybrid] using b
    | succ r ih =>
      have w := h _ (hybrid_mem a c (r+1))
      rcases List.mem_append.mp w with t|t
      · exact t
      · exact (none (mem_biUnion.mpr ⟨⟨r,hr⟩,mem_univ _,
          mem_filter.mpr ⟨mem_product.mpr ⟨a,c⟩,ih (by omega),t⟩⟩)).elim
  have eq : hybrid k z.1 z.2 = z.2 := by funext j; simp [hybrid,j.isLt]
  exact d (eq ▸ stay k le_rfl) f

def axisSum (I : Axes k) := ∑ i, (I i).card

theorem grid_obstruction (g : PrimeBox I W) (d : P.Disjoint J) (o : 1 ∈ P ++ J)
    (h : ∀ x ∈ vertices I, labelProd x ∈ P ++ J)
    (l : 2*m*W ≤ n) (r : (flat n P J).rank < 2^m) :
    (sideGrid I P).card * (sideGrid I J).card ≤
      m * axisSum I * (vertices I).card := by
  rw [← card_product]
  apply (card_le_card (cross_cover d h)).trans
  apply card_biUnion_le.trans
  unfold axisSum
  rw [mul_sum,sum_mul]
  apply sum_le_sum
  intro i _
  rw [mul_assoc]
  exact trace_bound g d o l r i

theorem grid_cut (g : PrimeBox I W) (d : P.Disjoint J) (o : 1 ∈ P ++ J)
    (h : ∀ x ∈ vertices I, labelProd x ∈ P ++ J)
    (u : (vertices I).card ≤ 3*(sideGrid I P).card)
    (v : (vertices I).card ≤ 3*(sideGrid I J).card)
    (l : 2*m*W ≤ n) (s : 9*m*axisSum I < (vertices I).card) :
    2^m ≤ (flat n P J).rank := by
  by_contra! r
  have a := grid_obstruction g d o h l r
  have b := Nat.mul_le_mul u v
  have z := Nat.mul_lt_mul_of_pos_right s (Nat.zero_lt_of_lt s)
  nlinarith

end GraphCounts.BitLayer.OnePass.Cut
