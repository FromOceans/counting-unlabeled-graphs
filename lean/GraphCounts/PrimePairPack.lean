import GraphCounts.PrimePairRank

/-! Use every subset, with no loss from choosing a common weight. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset Decode
open scoped Classical

variable {n a b W m : ℕ} {P J : List ℕ} {T : Finset ℕ}

theorem flat_swap (n : ℕ) (P J : List ℕ) :
    (flat n P J).rank = (flat n J P).rank := by
  rw [← Matrix.rank_transpose]
  apply congrArg Matrix.rank
  ext R U
  have h : (U.val.toList ++ R.val.toList).Perm (R.val.toList ++ U.val.toList) :=
    List.perm_append_comm
  simp only [Matrix.transpose_apply,flat,Matrix.of_apply,tensor,h.sum_eq,energy_perm h,z_perm h]

theorem subset_paired (d : P.Disjoint J) (o : 1 ∈ J) (u : 0 < a) (v : 0 < b)
    (c : Nat.Coprime a b) (l : 2*T.card*W ≤ n)
    (h : ∀ t ∈ T, 0 < t ∧ a.Coprime t ∧ b.Coprime t ∧
      a*t ∈ P ∧ b*t ∈ J ∧ a*t ≤ W ∧ b*t ≤ W) :
    Paired n a b P J (T.powerset.image Finset.val) := by
  refine ⟨u,v,c,o,d,?_,?_⟩
  · intro R r
    obtain ⟨D,y,rfl⟩ := mem_image.mp r
    have g := mem_powerset.mp y
    rw [sum_val,Finset.mul_sum]
    have e := sum_le_card_nsmul D (fun t => (a+b)*id t) (2*W) (by
      intro t ht
      obtain ⟨_,_,_,_,_,x,z⟩ := h t (g ht)
      change (a+b)*t ≤ 2*W
      rw [add_mul]
      omega)
    simp only [nsmul_eq_mul,Nat.cast_id] at e
    apply e.trans
    rw [← mul_assoc,mul_comm D.card]
    exact (Nat.mul_le_mul_right W (Nat.mul_le_mul_left _ (card_le_card g))).trans l
  · intro R r
    obtain ⟨D,y,rfl⟩ := mem_image.mp r
    intro t ht
    obtain ⟨x,z,g,i,j,_⟩ := h t (mem_powerset.mp y ht)
    exact ⟨x,z,g,i,j⟩

theorem subset_count (T : Finset ℕ) :
    (T.powerset.image Finset.val).card = 2^T.card := by
  rw [← card_powerset]
  exact card_image_of_injOn fun _ _ _ _ e => Finset.val_inj.mp e

theorem pack_pairs (d : P.Disjoint J) (o : 1 ∈ J) (u : 0 < a) (v : 0 < b)
    (c : Nat.Coprime a b) (l : 2*T.card*W ≤ n)
    (h : ∀ t ∈ T, 0 < t ∧ a.Coprime t ∧ b.Coprime t ∧
      a*t ∈ P ∧ b*t ∈ J ∧ a*t ≤ W ∧ b*t ≤ W) :
    2^T.card ≤ (flat n P J).rank := by
  rw [← subset_count]
  exact paired_rank (subset_paired d o u v c l h)

theorem pair_limit (d : P.Disjoint J) (o : 1 ∈ P ++ J)
    (u : 0 < a) (v : 0 < b) (c : Nat.Coprime a b) (l : 2*m*W ≤ n)
    (h : ∀ t ∈ T, 0 < t ∧ a.Coprime t ∧ b.Coprime t ∧
      a*t ∈ P ∧ b*t ∈ J ∧ a*t ≤ W ∧ b*t ≤ W)
    (r : (flat n P J).rank < 2^m) : T.card ≤ m := by
  by_contra! e
  obtain ⟨D,g,f⟩ := exists_subset_card_eq e.le
  rw [← f] at l r
  rcases List.mem_append.mp o with z|z
  · rw [flat_swap] at r
    apply (not_lt_of_ge (pack_pairs (T := D) d.symm z v u c.symm l ?_)) r
    intro t ht
    obtain ⟨x,y,k,i,j,s,w⟩ := h t (g ht)
    exact ⟨x,k,y,j,i,w,s⟩
  · exact (not_lt_of_ge (pack_pairs d z u v c l (fun t ht => h t (g ht)))) r

end GraphCounts.BitLayer.OnePass.Cut
