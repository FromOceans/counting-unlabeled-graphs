import GraphCounts.PrimeBorderRank

/-! Swap a single multiplicity between two partitions. Both new
weights are illegal, but each product retains its geometric mean. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset Decode
open scoped Classical
noncomputable section


variable {n s i : ℕ} {L K : List ℕ}

def exchange (i : ℕ) (L K : List ℕ) :=
  L.filter (fun j => decide (j ≠ i)) ++ List.replicate (K.count i) i

theorem exchange_count (i j : ℕ) (L K : List ℕ) :
    (exchange i L K).count j = if j = i then K.count j else L.count j := by
  rw [exchange,List.count_append,List.count_replicate]
  by_cases h : j = i
  · subst j
    have v : i ∉ L.filter (fun j => decide (j ≠ i)) := by simp
    rw [List.count_eq_zero_of_not_mem v]
    simp
  · rw [List.count_filter (by simpa using h)]
    simp [h,Ne.symm h]

theorem exchange_menu (x : OnMenu n L) (y : OnMenu n K) (i : ℕ) :
    OnMenu n (exchange i L K) := by
  intro j w
  rcases List.mem_append.mp w with h|h
  · exact x _ (List.mem_filter.mp h).1
  · obtain ⟨z,rfl⟩ := List.mem_replicate.mp h
    exact y _ (List.count_pos_iff.mp (Nat.pos_of_ne_zero z))

theorem exchange_weight (x : L.sum = n) (p : 0 < i) (y : L.count i ≠ K.count i) :
    (exchange i L K).sum ≠ n := by
  have e : (exchange i L L).Perm L := by
    apply List.perm_iff_count.mpr
    intro j; simp [exchange_count]
  have h := e.sum_eq.trans x
  rw [exchange,List.sum_append,List.sum_replicate_nat] at h ⊢
  intro z
  exact y (Nat.eq_of_mul_eq_mul_right p (Nat.add_left_cancel (h.trans z.symm)))

theorem exchange_product (f : Fin s → ℕ → ℕ → ℚ) (j : Fin s) (n i : ℕ) (L K : List ℕ) :
    localProd f (Icc 1 n) (exchange i L K) j * localProd f (Icc 1 n) (exchange i K L) j =
      localProd f (Icc 1 n) L j * localProd f (Icc 1 n) K j := by
  unfold localProd
  rw [← prod_mul_distrib,← prod_mul_distrib]
  apply prod_congr rfl
  intro k _
  rw [exchange_count,exchange_count]
  split
  · exact mul_comm _ _
  · rfl

theorem exchange_witness {p q : Nat.Partition n} (z : p ≠ q) :
    ∃ i, (exchange i p.parts.toList q.parts.toList).sum ≠ n ∧
      (exchange i q.parts.toList p.parts.toList).sum ≠ n := by
  have h : ∃ i, p.parts.toList.count i ≠ q.parts.toList.count i := by
    by_contra! e
    exact z (Nat.Partition.ext (by simpa using Multiset.coe_eq_coe.mpr (List.perm_iff_count.mpr e)))
  obtain ⟨i,w⟩ := h
  have g : 0 < i := by
    by_contra v
    have b : i ∉ Icc 1 n := fun k => v (mem_Icc.mp k).1
    exact w ((menu_zero (parts_menu p) b).trans (menu_zero (parts_menu q) b).symm)
  exact ⟨i,exchange_weight (by rw [Multiset.sum_toList,p.parts_sum]) g w,
    exchange_weight (by rw [Multiset.sum_toList,q.parts_sum]) g w.symm⟩

end
end GraphCounts.BitLayer.OnePass.Cut
