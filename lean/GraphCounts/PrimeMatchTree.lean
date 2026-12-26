import GraphCounts.PrimeMatchAxis

/-! Apply the weighted rectangle obstruction to a balanced subtree. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset Decode
open scoped Classical
noncomputable section

variable {w n k B q m r e : ℕ} {t : Contraction w} {out : Wire w →ₗ[ℚ] ℚ}

theorem match_tree (l : 8 ≤ B) (cap : 2^gridBits k B ≤ n)
    (cost : 2*q*(m*2^gridBits k B) ≤ n) (size : 5*r ≤ m)
    (gap : 2*r+4*e+1 ≤ q^2 * 2^(gridBits k B-k)*(r+1))
    (enough : 2 ≤ (vertices (dyadicAxes k B)).card)
    (density : 9*(2*m)*axisSum (dyadicAxes k B) < (vertices (dyadicAxes k B)).card)
    (all : ∀ x, 0 < x → x ≤ n → x ∈ leaves t) (nd : (leaves t).Nodup)
    (rep : ApproxPartitions e n t out) :
    2^r ≤ w*(m*2^gridBits k B+1) := by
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
    exact trace_limit g sep i (match_axis l (slice_tree c nd rep) sep
      (fun j p u => cover _ (all j p (u.trans cap))) cost size gap small i)
  have y := Nat.mul_le_mul b v
  change 9*(2*m)*axisSum I < (vertices I).card at density
  have z := Nat.mul_lt_mul_of_pos_right density (Nat.zero_lt_of_lt density)
  nlinarith only [y,z,a]

end
end GraphCounts.BitLayer.OnePass.Cut
