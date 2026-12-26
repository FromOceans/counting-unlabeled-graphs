import GraphCounts.PrimeDownMenu

/-! A term simultaneously large at two partitions consumes mass at a
downward neighbor of the first and an illegal input near the second. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset Decode
open scoped Classical
noncomputable section


variable {n s : ℕ} {f : Fin s → ℕ → ℕ → ℚ} {ε : ℚ} {p q : Nat.Partition n}

def termAt (f : Fin s → ℕ → ℕ → ℚ) (p : Nat.Partition n) (j : Fin s) :=
  localProd f (Icc 1 n) p.parts.toList j

def downCharge (f : Fin s → ℕ → ℕ → ℚ) (p : Nat.Partition n) (j : Fin s) :=
  ∑ i ∈ Icc 1 n, ∑ y ∈ range (lowerCount p i),
    localProd f (Icc 1 n) (neighborAt p.parts.toList i y) j

theorem down_total (h : TestsWithin n ε f) (a : 0 ≤ ε)
    (v : 2 ≤ n) (p : Nat.Partition n) :
    ∑ j, downCharge f p j ≤ ((n-1:ℕ):ℚ)*ε := by
  have e : p.parts.toList.sum = n := by rw [Multiset.sum_toList,p.parts_sum]
  unfold downCharge
  rw [sum_comm]
  apply le_trans _ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (lower_budget p v)) a)
  rw [Nat.cast_sum,sum_mul]
  apply sum_le_sum
  intro i w
  rw [sum_comm]
  have t (y) (u : y ∈ range (lowerCount p i)) :
      productValue f n (neighborAt p.parts.toList i y) ≤ ε := by
    apply neighbor_value h (parts_menu p) e w
    have b := mem_range.mp u
    have k := mem_range.mp (menu_count_bound (parts_menu p) e w)
    unfold lowerCount at b
    exact mem_erase.mpr ⟨by split at b <;> omega,mem_range.mpr (by split at b <;> omega)⟩
  have z := sum_le_card_nsmul (range (lowerCount p i)) _ ε t
  rw [card_range,nsmul_eq_mul] at z
  exact z

theorem cross_charge (h : TestsWithin n ε f) (v : 2 ≤ n)
    (b : ∀ j i k, 0 ≤ f j i k) (z : p ≠ q) (j : Fin s) :
    termAt f p j * termAt f q j ≤ downCharge f p j * ε := by
  obtain ⟨i,w,t⟩ := lower_slot v z
  have m : q.parts.toList.count i < p.parts.toList.count i := by
    unfold lowerCount at t; split at t <;> omega
  have nn (L : List ℕ) (k : Fin s) : 0 ≤ localProd f (Icc 1 n) L k :=
    prod_nonneg fun _ _ => b _ _ _
  let U := exchange i p.parts.toList q.parts.toList
  let V := exchange i q.parts.toList p.parts.toList
  have y : localProd f (Icc 1 n) U j ≤ downCharge f p j := by
    let F := fun i k => localProd f (Icc 1 n) (neighborAt p.parts.toList i k) j
    have e : U = neighborAt p.parts.toList i (q.parts.toList.count i) := by
      simp [U,neighborAt,exchange]
    rw [e]
    exact (single_le_sum (f := F i) (fun _ _ => nn _ _) (mem_range.mpr t)).trans
      (single_le_sum (f := fun l => ∑ k ∈ range (lowerCount p l), F l k)
        (fun _ _ => sum_nonneg fun _ _ => nn _ _) w)
  have g : localProd f (Icc 1 n) V j ≤ ε := by
    have u := h _ (exchange_menu (parts_menu q) (parts_menu p) i)
    rw [if_neg (Ne.symm (exchange_weight (by rw [Multiset.sum_toList,q.parts_sum])
      (mem_Icc.mp w).1 m.ne)),sub_zero] at u
    exact (single_le_sum (f := localProd f (Icc 1 n) V) (fun _ _ => nn _ _) (mem_univ j)).trans
      ((le_abs_self _).trans u)
  unfold termAt
  rw [← exchange_product f j n i]
  exact mul_le_mul y g (nn _ _) ((nn _ _).trans y)

end
end GraphCounts.BitLayer.OnePass.Cut
