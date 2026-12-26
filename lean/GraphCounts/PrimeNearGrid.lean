import GraphCounts.PrimeNearPair
import GraphCounts.PrimeGridCut

/-! The same crossing argument applies when the residual products
have large totients. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset Decode
open scoped Classical
noncomputable section

variable {n a b W m e k w : ℕ} {P J : List ℕ} {T : Finset ℕ} {I : Axes k}

theorem near_pack (d : P.Disjoint J) (o : 1 ∈ J) (u : 0 < a) (v : 0 < b)
    (c : Nat.Coprime a b) (l : 2*T.card*W ≤ n)
    (h : ∀ t ∈ T, 0 < t ∧ a.Coprime t ∧ b.Coprime t ∧
      a*t ∈ P ∧ b*t ∈ J ∧ a*t ≤ W ∧ b*t ≤ W)
    (big : ∀ t ∈ T, 2*T.card+4*e+1 ≤ t.totient)
    (x : SmallCut e n P J w) : 2^T.card ≤ w := by
  rw [← subset_count]
  apply near_pair (m := T.card) (subset_paired d o u v c l h) (subset_count T).le _ x
  intro R r t ht
  obtain ⟨D,y,rfl⟩ := mem_image.mp r
  exact big t (mem_powerset.mp y ht)

def WideResidual (I : Axes k) (m e : ℕ) :=
  ∀ i, ∀ x ∈ vertices I, 2*m+4*e+1 ≤ (residualProd i x).totient

theorem near_fiber (d : P.Disjoint J) (o : 1 ∈ P ++ J)
    (l : 2*m*W ≤ n) (big : WideResidual I m e)
    (x : SmallCut e n P J w) (r : w < 2^m) (i : Fin k) :
    FiberLimit I W m P J i := by
  intro a b T u v c h ht
  by_contra! y
  obtain ⟨D,g,f⟩ := exists_subset_card_eq y.le
  have z (t) (j : t ∈ D) : 2*D.card+4*e+1 ≤ t.totient := by
    obtain ⟨p,hp,rfl⟩ := ht t (g j)
    rw [f]
    exact big i p hp
  rw [← f] at l r
  rcases List.mem_append.mp o with j|j
  · apply (not_lt_of_ge (near_pack d.symm j v u c.symm l _ z (small_swap x))) r
    intro t jt
    obtain ⟨p,q,k',a',b',s,t'⟩ := h t (g jt)
    exact ⟨p,k',q,b',a',t',s⟩
  · exact (not_lt_of_ge (near_pack d j u v c l (fun t jt => h t (g jt)) z x)) r

theorem near_grid (g : PrimeBox I W) (d : P.Disjoint J) (o : 1 ∈ P ++ J)
    (h : ∀ x ∈ vertices I, labelProd x ∈ P ++ J)
    (u : (vertices I).card ≤ 3*(sideGrid I P).card)
    (v : (vertices I).card ≤ 3*(sideGrid I J).card)
    (l : 2*m*W ≤ n) (s : 9*m*axisSum I < (vertices I).card)
    (big : WideResidual I m e) (x : SmallCut e n P J w) : 2^m ≤ w := by
  by_contra! r
  have a : (sideGrid I P).card * (sideGrid I J).card ≤
      m * axisSum I * (vertices I).card := by
    rw [← card_product]
    apply (card_le_card (cross_cover d h)).trans
    apply card_biUnion_le.trans
    unfold axisSum
    rw [mul_sum,sum_mul]
    apply sum_le_sum
    intro i _
    rw [mul_assoc]
    exact trace_limit g d i (near_fiber d o l big x r i)
  have b := Nat.mul_le_mul u v
  have z := Nat.mul_lt_mul_of_pos_right s (Nat.zero_lt_of_lt s)
  nlinarith

end
end GraphCounts.BitLayer.OnePass.Cut
