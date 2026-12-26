import GraphCounts.PrimeMatchAxis

/-! Apply the weighted rectangle obstruction to a balanced subtree. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset Decode
open scoped Classical
noncomputable section

variable {w n k B q m r e : ℕ} {t : Contraction w} {out : Wire w →ₗ[ℚ] ℚ}

def Touches (u : ℕ) (P : List ℕ) := ∃ i ∈ P, 0 < i ∧ i ≤ u

def CutBudget (e n u c : ℕ) (t : Contraction w) :=
  ∀ s, Subtree s t → Touches u (leaves s) → Touches u (outside s t) →
    Slice e n (leaves s) (outside s t) c

theorem slice_budget {u : ℕ} (nd : (leaves t).Nodup) (rep : ApproxPartitions e n t out) :
    CutBudget e n u w t := fun _ a _ _ => slice_tree a nd rep

theorem match_tree_cuts {u W : ℕ} (l : 8 ≤ B) (cap : 2^gridBits k B ≤ u)
    (cost : 2*q*(m*2^gridBits k B) ≤ n) (size : 5*r ≤ m)
    (gap : 2*r+4*e+1 ≤ q^2 * 2^(gridBits k B-k)*(r+1))
    (enough : 2 ≤ (vertices (dyadicAxes k B)).card)
    (density : 9*(2*m)*axisSum (dyadicAxes k B) < (vertices (dyadicAxes k B)).card)
    (all : ∀ x, 0 < x → x ≤ u → x ∈ leaves t)
    (rep : CutBudget e n u W t) :
    2^r ≤ W*(m*2^gridBits k B+1) := by
  let I := dyadicAxes k B
  have g : PrimeBox I (2^gridBits k B) := dyadic_box k B
  have h (x) (y : x ∈ vertices I) : labelProd x ∈ leaves t := by
    apply all _ _ ((g.cap x y).trans cap)
    exact prod_pos fun j _ => (g.prime j _ (Fintype.mem_piFinset.mp y j)).pos
  have full : sideGrid I (leaves t) = vertices I := filter_true_of_mem h
  obtain ⟨s,c,b,d⟩ := grid_subtree (t := t) g enough (by rw [full]; omega)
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
  have v : (vertices I).card ≤ 3*(sideGrid I (outside s t)).card := by omega
  change 2 ≤ (vertices I).card at enough
  have touch (P : List ℕ) (z : (vertices I).card ≤ 3*(sideGrid I P).card) : Touches u P := by
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (sideGrid I P).card by omega)
    obtain ⟨a,y⟩ := mem_filter.mp hx
    exact ⟨_,y,prod_pos (fun j _ => (g.prime j _ (Fintype.mem_piFinset.mp a j)).pos),
      (g.cap x a).trans cap⟩
  have budget := rep s c (touch _ b) (touch _ v)
  by_contra! small
  have a : (sideGrid I (leaves s)).card * (sideGrid I (outside s t)).card ≤
      2*m * axisSum I * (vertices I).card := by
    rw [← card_product]
    apply (card_le_card (cross_cover sep (fun x hx => cover _ (h x hx)))).trans
    apply card_biUnion_le.trans
    unfold axisSum
    rw [mul_sum,sum_mul]
    apply sum_le_sum
    intro i _
    rw [mul_assoc]
    exact trace_limit g sep i (match_axis l budget sep
      (fun j p u => cover _ (all j p (u.trans cap))) cost size gap small i)
  have y := Nat.mul_le_mul b v
  change 9*(2*m)*axisSum I < (vertices I).card at density
  have z := Nat.mul_lt_mul_of_pos_right density (Nat.zero_lt_of_lt density)
  nlinarith only [y,z,a]

theorem match_tree (l : 8 ≤ B) (cap : 2^gridBits k B ≤ n)
    (cost : 2*q*(m*2^gridBits k B) ≤ n) (size : 5*r ≤ m)
    (gap : 2*r+4*e+1 ≤ q^2 * 2^(gridBits k B-k)*(r+1))
    (enough : 2 ≤ (vertices (dyadicAxes k B)).card)
    (density : 9*(2*m)*axisSum (dyadicAxes k B) < (vertices (dyadicAxes k B)).card)
    (all : ∀ x, 0 < x → x ≤ n → x ∈ leaves t) (nd : (leaves t).Nodup)
    (rep : ApproxPartitions e n t out) :
    2^r ≤ w*(m*2^gridBits k B+1) := by
  exact match_tree_cuts l cap cost size gap enough density all (slice_budget nd rep)

end
end GraphCounts.BitLayer.OnePass.Cut
