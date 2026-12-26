import GraphCounts.PrimeMatchRank

/-! The residual itself is a length. One end of every crossing lies
opposite that length. Pass to a common orientation. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset Decode
open scoped Classical
noncomputable section

variable {P J : List ℕ} {m q W n w e d r a b : ℕ} {T : Finset ℕ}

theorem choose_side (s : 2*m ≤ T.card) (u : ∀ i ∈ T, i ∈ P ++ J) :
    ∃ Y ⊆ T, Y.card = m ∧ ((∀ i ∈ Y, i ∈ P) ∨ (∀ i ∈ Y, i ∈ J)) := by
  let A := T.filter fun i => i ∈ P
  let B := T.filter fun i => i ∈ J
  have y : T ⊆ A ∪ B := by
    intro i hi
    exact mem_union.mpr ((List.mem_append.mp (u i hi)).imp
      (fun v => mem_filter.mpr ⟨hi,v⟩) (fun v => mem_filter.mpr ⟨hi,v⟩))
  have g := (card_le_card y).trans (card_union_le A B)
  by_cases h : m ≤ A.card
  · obtain ⟨Y,z,c⟩ := exists_subset_card_eq h
    exact ⟨Y,z.trans (filter_subset _ _),c,Or.inl (fun i hi => (mem_filter.mp (z hi)).2)⟩
  · obtain ⟨Y,z,c⟩ := exists_subset_card_eq (by omega : m ≤ B.card)
    exact ⟨Y,z.trans (filter_subset _ _),c,Or.inr (fun i hi => (mem_filter.mp (z hi)).2)⟩

theorem match_fiber (x : Slice e n P J w) (one : 1 ∈ P ++ J) (dis : P.Disjoint J)
    (l : GoodLetters T W d) (cover : ∀ i ∈ T, i ∈ P ++ J)
    (u : 0 < a) (v : 0 < b)
    (p : ∀ t ∈ T, 0 < t ∧ a.Coprime t ∧ b.Coprime t ∧
      a*t ∈ P ∧ b*t ∈ J ∧ a*t ≤ W ∧ b*t ≤ W)
    (cost : 2*q*(m*W) ≤ n) (size : 5*r ≤ m)
    (gap : 2*r+4*e+1 ≤ q^2*(min a b)*((r+1)*d))
    (small : w*(m*W+1) < 2^r) : T.card ≤ 2*m := by
  by_contra! z
  obtain ⟨Y,y,c,o⟩ := choose_side z.le cover
  have aux (i j : ℕ) (b : min a b ≤ i*j) (h : MatchData P J Y i j W) : False := by
    have g := gap.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ b))
    rw [← c] at cost size small
    exact (not_lt_of_ge (match_either x one h (fun t ht => l t (y ht)) cost size g)) small
  rcases o with left|right
  · apply aux 1 b (by simp)
    refine ⟨dis,by decide,v,by simp,?_⟩
    intro t ht
    obtain ⟨_,_,j,_,k,_,w⟩ := p t (y ht)
    simpa using And.intro j (And.intro (left t ht) (And.intro k w))
  · apply aux a 1 (by simp)
    refine ⟨dis,u,by decide,by simp,?_⟩
    intro t ht
    obtain ⟨_,j,_,k,_,w,_⟩ := p t (y ht)
    simpa using And.intro j (And.intro k (And.intro (right t ht) w))

end
end GraphCounts.BitLayer.OnePass.Cut
