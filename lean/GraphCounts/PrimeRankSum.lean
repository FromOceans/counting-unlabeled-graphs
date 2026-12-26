import GraphCounts.PrimeRankUpper

/-! Sum all cut ranks with a nonempty suffix, charging disjoint
subsets of the final cache. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset
open scoped Classical
noncomputable section

def rankAt (n i : ℕ) :=
  (flat n ((OnePass.order n).take i) ((OnePass.order n).drop i)).rank

def maxRank (n : ℕ) := (range (OnePass.order n).length).sup (rankAt n)
def sumRank (n : ℕ) := ∑ i ∈ range (OnePass.order n).length, rankAt n i

theorem lower_rank (n : ℕ) {p : ℕ} (g : Nat.Prime p) (v : 5 ≤ p) :
    (smoothBags n p (p+1)).card ≤ maxRank n := by
  obtain ⟨P,J,e,j,b⟩ := cut_rank_lower n g v
  have h : P.length ∈ range (OnePass.order n).length := by
    rw [mem_range,e,List.length_append]
    have := List.length_pos_of_ne_nil j
    omega
  apply le_trans _ (le_sup (f := rankAt n) h)
  rwa [rankAt,e,List.take_left,List.drop_left]

theorem max_le_sum (n : ℕ) : maxRank n ≤ sumRank n := by
  apply Finset.sup_le
  exact fun _ h => single_le_sum (f := rankAt n) (fun _ _ => Nat.zero_le _) h

theorem sum_le_cache (n m : ℕ) : sumRank n ≤ (evaluate n m).2.size := by
  let I := OnePass.order n
  let S := range I.length
  let f := fun i => sliceKeys n m (I.drop i)
  have d : (↑S : Set ℕ).PairwiseDisjoint f := by
    intro i hi j hj ne
    apply Finset.disjoint_left.mpr
    intro q u v
    have w : I.drop i = I.drop j :=
      (mem_filter.mp u).2.symm.trans (mem_filter.mp v).2
    have t := congrArg List.length w
    simp only [List.length_drop] at t
    have := mem_range.mp (show i ∈ S from hi)
    have := mem_range.mp (show j ∈ S from hj)
    omega
  have b : S.biUnion f ⊆ (evaluate n m).2.keys.toFinset := by
    intro q h
    obtain ⟨_,_,u⟩ := mem_biUnion.mp h
    exact (mem_filter.mp u).1
  have v := card_le_card b
  rw [card_biUnion d,List.toFinset_card_of_nodup Std.HashMap.nodup_keys,
    Std.HashMap.length_keys] at v
  apply le_trans _ v
  apply sum_le_sum
  intro i hi
  exact rank_slice n m _ _ (List.take_append_drop i I).symm
    (mt List.drop_eq_nil_iff.mp (not_le.mpr (mem_range.mp hi)))

theorem rank_chain (n m : ℕ) :
    maxRank n ≤ sumRank n ∧ sumRank n ≤ (evaluate n m).2.size :=
  ⟨max_le_sum n,sum_le_cache n m⟩

end
end GraphCounts.BitLayer.OnePass.Cut
