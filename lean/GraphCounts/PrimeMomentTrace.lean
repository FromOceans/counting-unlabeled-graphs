import GraphCounts.PrimeCenterCost

/-! A two-step shift of powers has nonnegative spectrum. Its trace
controls the largest node even for inexact moments. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset Decode
open scoped Classical
noncomputable section


variable {n : ℕ} {A B U V P : SquareQ n} {ε : ℚ} {x : Fin n → ℚ}

theorem two_ratio (e : A = U*V) (g : B = U*Matrix.diagonal (fun i => x i ^ 2)*V)
    (h : Fintype.card (Fin n) ≤ A.rank) :
    ∃ P : SquareQ n, P*A = B ∧ P.trace = ∑ i, x i ^ 2 := by
  obtain ⟨H,t⟩ := square_right_inverse h
  have u : U*(V*H) = 1 := by rw [← mul_assoc,← e,t]
  have r := Matrix.mul_eq_one_comm.mp u
  refine ⟨U*Matrix.diagonal (fun i => x i ^ 2)*(V*H),?_,?_⟩
  · rw [e,g,← mul_assoc _ U V,mul_assoc _ (V*H) U,r,mul_one]
  · rw [Matrix.trace_mul_cycle,r,one_mul,Matrix.trace_diagonal]

def stepTwo (i j : Fin n) : ℚ := if rowWeight i = rowWeight j + 2 then 1 else 0

theorem ratio_rows (a : CloseId A ε) (g : P*A = B) (i j : Fin n) :
    |P i j - B i j| ≤ (∑ k, |P i k|)*ε := by
  have e : P i j - B i j =
      ∑ k, P i k * ((if k = j then 1 else 0)-A k j) := by
    rw [← g,Matrix.mul_apply]
    simp only [mul_sub,sum_sub_distrib,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,if_true]
  rw [e,sum_mul]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro k _
  rw [abs_mul,abs_sub_comm]
  exact mul_le_mul_of_nonneg_left (a k j) (abs_nonneg _)

theorem step_two_row (i : Fin n) : (∑ j, |stepTwo i j|) ≤ 1 := by
  by_cases y : ∃ j : Fin n, rowWeight i = rowWeight j + 2
  · obtain ⟨j,h⟩ := y
    rw [sum_eq_single j]
    · simp [stepTwo,h]
    · intro k _ ne
      have v : rowWeight i ≠ rowWeight k + 2 := fun w => ne (row_inj (by omega))
      simp [stepTwo,v]
    · simp
  · push_neg at y
    simp [stepTwo,y]

theorem step_two_trace (a : CloseId A ε) (b : ∀ i j, |B i j - stepTwo i j| ≤ ε)
    (p : 0 ≤ ε) (z : (n:ℚ)*ε ≤ 1/4) (g : P*A = B) :
    P.trace ≤ 3*n*ε := by
  have m (i j : Fin n) :
      |P i j - stepTwo i j| ≤ (∑ k, |P i k|)*ε+ε :=
    (abs_sub_le _ (B i j) _).trans (add_le_add (ratio_rows a g i j) (b i j))
  have h (i : Fin n) : P i i ≤ 3*ε := by
    let M := ∑ k, |P i k|
    have w : 0 ≤ M := by unfold M; positivity
    have r : M ≤ ∑ j, ((M*ε+ε) + |stepTwo i j|) := by
      apply sum_le_sum
      intro j _
      have y := abs_add_le (P i j - stepTwo i j) (stepTwo i j)
      rw [sub_add_cancel] at y
      exact y.trans (add_le_add (m i j) le_rfl)
    rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at r
    have u : M ≤ 2 := by nlinarith only [r,z,step_two_row i,mul_le_mul_of_nonneg_right z w]
    have v := m i i
    rw [show stepTwo i i = 0 from if_neg (by omega),sub_zero] at v
    apply (le_abs_self _).trans
    exact v.trans (by change M*ε+ε ≤ 3*ε; nlinarith)
  change (∑ i, P i i) ≤ _
  have q := sum_le_card_nsmul univ (fun i => P i i) (3*ε) (fun i _ => h i)
  rw [card_univ,Fintype.card_fin,nsmul_eq_mul] at q
  exact q.trans_eq (by ring)

end
end GraphCounts.BitLayer.OnePass.Cut
