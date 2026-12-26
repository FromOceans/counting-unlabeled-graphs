import GraphCounts.PrimeFlipMass

/-! Pack every subset of a set of lengths into weight n using ones.
The normalizing mass of one term is shared by all these subsets. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset Decode
open scoped Classical
noncomputable section


variable {n s : ℕ} {f : Fin s → ℕ → ℕ → ℚ} {ε : ℚ} {D T : Finset ℕ} {L : List ℕ}

def cubeWord (n : ℕ) (T : Finset ℕ) :=
  T.toList ++ List.replicate (n - ∑ i ∈ T, i) 1

theorem cube_word (w : T ⊆ D) (b : D ⊆ Icc 2 n) (p : 0 < n)
    (m : ∑ i ∈ D, i ≤ n) : OnMenu n (cubeWord n T) ∧ (cubeWord n T).sum = n := by
  constructor
  · intro i h
    rcases List.mem_append.mp h with u|u
    · have := mem_Icc.mp (b (w (mem_toList.mp u))); omega
    · rw [(List.mem_replicate.mp u).2]; exact ⟨by decide,p⟩
  · rw [cubeWord,List.sum_append,sum_toList,List.sum_replicate_nat,mul_one]
    exact Nat.add_sub_of_le ((sum_le_sum_of_subset w).trans m)

theorem cube_count (n : ℕ) (T : Finset ℕ) {i : ℕ} (b : 2 ≤ i) :
    (cubeWord n T).count i = if i ∈ T then 1 else 0 := by
  rw [cubeWord,List.count_append,List.count_replicate]
  have t : 1 ≠ i := by omega
  simp [t]
  split
  next h => exact List.count_eq_one_of_mem (nodup_toList T) (mem_toList.mpr h)
  next h => exact List.count_eq_zero_of_not_mem (by simpa using h)

def cubeProb (f : Fin s → ℕ → ℕ → ℚ) (D T : Finset ℕ) (j : Fin s) :=
  ((∏ i ∈ T, f j i 1) * ∏ i ∈ D \ T, f j i 0) / cubeTotal f D j

theorem cube_prob_sum (f : Fin s → ℕ → ℕ → ℚ) (D : Finset ℕ) (j : Fin s) :
    ∑ T ∈ D.powerset, cubeProb f D T j ≤ 1 := by
  unfold cubeProb
  simp only [div_eq_mul_inv]
  rw [← sum_mul,← div_eq_mul_inv,← prod_add]
  change cubeTotal f D j / cubeTotal f D j ≤ 1
  by_cases z : cubeTotal f D j = 0
  · simp [z]
  · exact (div_self z).le

theorem cube_prob_large (h : TestsWithin n ε f) (a : 0 ≤ ε) (p : ε < 1)
    (v : ∀ j i k, 0 ≤ f j i k) (b : D ⊆ Icc 2 n) (r : 0 < n)
    (m : ∑ i ∈ D, i ≤ n) (w : T ⊆ D) :
    (1-ε)^D.card ≤ ∑ j, cubeProb f D T j := by
  obtain ⟨u,x⟩ := cube_word w b r m
  have z : D ⊆ Icc 1 n := b.trans (Icc_subset_Icc (by decide) le_rfl)
  obtain ⟨j,y,l⟩ := flip_mass h a p v z u x (by
    intro i t
    rw [cube_count n T (mem_Icc.mp (b t)).1]
    split <;> omega)
  apply le_trans _ (single_le_sum (f := cubeProb f D T) _ (mem_univ j))
  · rw [cubeProb,le_div_iff₀ y,mul_comm (∏ i ∈ T, f j i 1)]
    apply l.trans_eq
    unfold localProd
    rw [← prod_sdiff w]
    congr 1
    · apply prod_congr rfl
      intro i hi
      obtain ⟨a,c⟩ := mem_sdiff.mp hi
      rw [cube_count n T (mem_Icc.mp (b a)).1,if_neg c]
    · apply prod_congr rfl
      intro i hi
      rw [cube_count n T (mem_Icc.mp (b (w hi))).1,if_pos hi]
  · intro k _
    unfold cubeProb cubeTotal
    exact div_nonneg (mul_nonneg (prod_nonneg fun _ _ => v _ _ _)
      (prod_nonneg fun _ _ => v _ _ _)) (prod_nonneg fun _ _ => add_nonneg (v _ _ _) (v _ _ _))

end
end GraphCounts.BitLayer.OnePass.Cut
