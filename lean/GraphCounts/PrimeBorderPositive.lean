import GraphCounts.PrimeSwapValue

/-! Vanishing errors do not reduce the number of nonnegative
products. A large summand cannot cover two partitions at once. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset Decode
open scoped Classical
noncomputable section


variable {n s : ℕ} {ε : ℚ} {f : Fin s → ℕ → ℕ → ℚ}

theorem positive_stable (h : TestsWithin n ε f) (a : 0 ≤ ε)
    (v : ∀ j i k, 0 ≤ f j i k) (b : Fintype.card (Nat.Partition n) * ε < 1) :
    Fintype.card (Nat.Partition n) ≤ s := by
  by_contra! u
  let F := fun L => localProd f (Icc 1 n) L
  have y : ((s:ℚ)+1)*ε < 1 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt u) a) b
  have nn (L j) : 0 ≤ F L j := prod_nonneg (fun _ _ => v _ _ _)
  have big (p : Nat.Partition n) : ∃ j, ε < F p.parts.toList j := by
    have g := h _ (parts_menu p)
    rw [Multiset.sum_toList,p.parts_sum,if_pos rfl,abs_le] at g
    by_contra! t
    have z : productValue f n p.parts.toList ≤ (s:ℚ)*ε := by
      simpa using sum_le_card_nsmul univ (F p.parts.toList) ε (fun j _ => t j)
    linarith
  have small (L : List ℕ) (p : OnMenu n L) (q : L.sum ≠ n) (j : Fin s) : F L j ≤ ε := by
    have g := h _ p
    rw [if_neg (Ne.symm q),sub_zero] at g
    exact (single_le_sum (f := F L) (fun i _ => nn L i) (mem_univ j)).trans
      ((le_abs_self _).trans g)
  choose r c using big
  have inj : Function.Injective r := by
    intro p q z
    by_contra ne
    obtain ⟨i,t,w⟩ := exchange_witness ne
    have l := small _ (exchange_menu (parts_menu p) (parts_menu q) i) t (r q)
    have m := small _ (exchange_menu (parts_menu q) (parts_menu p) i) w (r q)
    have d := mul_le_mul l m (nn _ _) a
    unfold F at d
    rw [exchange_product] at d
    have e := c p
    rw [z] at e
    exact not_lt_of_ge d (mul_lt_mul_of_le_of_lt_of_nonneg_of_pos e.le (c q) a (a.trans_lt e))
  exact not_le_of_gt u (by simpa using Fintype.card_le_of_injective r inj)

def deltaFactor (p : Nat.Partition n) (i k : ℕ) : ℚ :=
  if p.parts.toList.count i = k then 1 else 0

theorem delta_product {L : List ℕ} (h : OnMenu n L) (p : Nat.Partition n) :
    ∏ i ∈ Icc 1 n, deltaFactor p i (L.count i) = if p.parts = (L : Histogram) then 1 else 0 := by
  by_cases y : p.parts = (L : Histogram)
  · have t : p.parts.toList.Perm L := Multiset.coe_eq_coe.mp (by rw [Multiset.coe_toList,y])
    rw [if_pos y]
    simp [deltaFactor,t.count_eq]
  · rw [if_neg y]
    have d : ∃ i ∈ Icc 1 n, p.parts.toList.count i ≠ L.count i := by
      by_contra! u
      apply y
      rw [← Multiset.coe_toList p.parts]
      apply Multiset.coe_eq_coe.mpr
      apply List.perm_iff_count.mpr
      intro i
      by_cases z : i ∈ Icc 1 n
      · exact u i z
      · exact (menu_zero (parts_menu p) z).trans (menu_zero h z).symm
    obtain ⟨i,l,w⟩ := d
    exact prod_eq_zero l (if_neg w)

theorem positive_test (n : ℕ) :
    ∃ f : Fin (Fintype.card (Nat.Partition n)) → ℕ → ℕ → ℚ,
      (∀ j i k, 0 ≤ f j i k) ∧ TestsWeight n f := by
  let E := (Fintype.equivFin (Nat.Partition n)).symm
  refine ⟨fun j => deltaFactor (E j),by intros; dsimp only [deltaFactor]; split <;> norm_num,?_⟩
  intro L h
  let G := fun p : Nat.Partition n => ∏ i ∈ Icc 1 n, deltaFactor p i (L.count i)
  change (∑ j, G (E j)) = _
  rw [Equiv.sum_comp E G]
  by_cases a : n = L.sum
  · let p : Nat.Partition n := ⟨(L : Histogram),fun {i} w => (h i (Multiset.mem_coe.mp w)).1,
      by simpa using a.symm⟩
    rw [if_pos a,Fintype.sum_eq_single p]
    · exact (delta_product h p).trans (if_pos rfl)
    · intro q ne
      exact (delta_product h q).trans (if_neg (fun e => ne (Nat.Partition.ext e)))
  · rw [if_neg a]
    apply sum_eq_zero
    intro p _
    apply (delta_product h p).trans
    apply if_neg
    intro e
    exact a (by simpa [e] using p.parts_sum.symm)

end
end GraphCounts.BitLayer.OnePass.Cut
