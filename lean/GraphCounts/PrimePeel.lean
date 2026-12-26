import GraphCounts.PrimeStaircase

/-! Eliminate a block by replacing its empty assignment with the
empty assignment minus a combination of positive assignments.
At or above target weight the correction always vanishes. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset Decode
open scoped Classical
noncomputable section


variable {s b n : ℕ} {S : Finset (Fin s)} {D J : Finset ℕ}
    {f : Fin s → ℕ → ℕ → ℚ} {a : Fin s → ℚ}

theorem remove_group (h : D ⊆ J) (one : 1 ∈ J \ D) (B : WeightBlock n b D)
    (v : BoundaryData n f S a J) :
    ∃ T : Finset (Fin s), ∃ g : Fin s → ℚ, T.card + b ≤ S.card ∧
      BoundaryData n f T g (J \ D) := by
  let z := localProd f D []
  let U := fun i => localProd f D (B.row i)
  obtain ⟨c,y⟩ := sparse_substitution (staircase h one B v) z
  let T := survive S U z c
  let g := fun j => a j * (z j - combineRows U c j)
  refine ⟨T,g,by simpa only [Fintype.card_fin] using y,?_⟩
  intro L q p
  have l : ∀ i ∈ L, i ∈ J := fun i hi => (mem_sdiff.mp (q _ hi)).1
  have empty (j : Fin s) :
      localProd f J L j = z j * localProd f (J \ D) L j :=
    split_local (X := []) h (by simp) q f j
  have vanish (i : Fin b) : sepSum f S a J (B.row i ++ L) = 0 := by
    have r : ∀ k ∈ B.row i ++ L, k ∈ J :=
      fun k w => (List.mem_append.mp w).elim (fun u => h (B.valid _ _ u)) (l k)
    have u : n < (B.row i ++ L).sum := by rw [List.sum_append]; have := B.pos i; omega
    exact not_ne_iff.mp (mt (v _ r u.le).mp u.ne')
  have eq : sepSum f T g (J \ D) L =
      sepSum f S a J L - ∑ i, c i * sepSum f S a J (B.row i ++ L) := by
    rw [sum_blocks h B q]
    unfold sepSum
    rw [sum_subset (show T ⊆ S from filter_subset _ _) ?_,← sum_sub_distrib]
    · apply sum_congr rfl
      intro j _
      rw [empty]
      unfold g U
      ring
    · intro j hj w
      have y : z j = combineRows U c j := by
        by_contra ne
        exact w (mem_filter.mpr ⟨hj,ne⟩)
      simp [g,y]
  simp only [eq,vanish,mul_zero,sum_const_zero,sub_zero]
  exact v _ l p

theorem masked_boundary {e : ℕ} (h : MaskedProducts n e f) :
    BoundaryData n f univ (fun _ => 1) (Icc 1 n) := by
  intro L y _
  have p : OnMenu n L := fun i w => mem_Icc.mp (y i w)
  have a := h L p
  have eq : sepSum f univ (fun _ => 1) (Icc 1 n) L = productValue f n L := by
    simp [sepSum,localProd,productValue]
  rw [eq]
  by_cases t : L.sum = n
  · have b : 0 < tensor n L [] := by
      have := z_list_pos L (fun i w => (p i w).1)
      have := Nat.factorial_pos n
      simp only [tensor,List.append_nil,t,if_true]
      positivity
    exact iff_of_true (pos_of_mul_pos_right (b.trans_le a.1) (by positivity)).ne' t
  · have b := a.2
    rw [tensor,List.append_nil,if_neg t,mul_zero] at b
    exact iff_of_false (not_ne_iff.mpr (abs_nonpos_iff.mp b)) t

end
end GraphCounts.BitLayer.OnePass.Cut
