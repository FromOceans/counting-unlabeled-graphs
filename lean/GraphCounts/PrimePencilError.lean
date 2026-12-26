import GraphCounts.PrimePencil

/-! Entrywise control of the ratio of two perturbed slices. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset Decode
open scoped Classical
noncomputable section


variable {n : ℕ} {A B P : SquareQ n} {ε : ℚ}

def shiftFour (i j : Fin n) : ℚ := if rowWeight i = rowWeight j + 4 then 1 else 0

def CloseId (A : SquareQ n) (ε : ℚ) :=
  ∀ i j, |A i j - (if i = j then 1 else 0)| ≤ ε

def CloseShift (B : SquareQ n) (ε : ℚ) :=
  ∀ i j, |B i j - shiftFour i j| ≤ ε

theorem id_rank (v : 0 < n) (x : CloseId A ε) (a : 0 ≤ ε) (b : (n:ℚ)*ε ≤ 1/4) :
    Fintype.card (Fin n) ≤ A.rank := by
  have c : (1:ℚ) ≤ n := by exact_mod_cast v
  have z : ε ≤ 1/4 := by nlinarith
  have y (j : Fin n) : 1-ε ≤ A j j := by
    have h := x j j
    rw [if_pos rfl,abs_le] at h
    linarith
  apply scaled_full_rank A (fun _ => 1) (by intros; norm_num)
  · intro j; linarith [y j]
  · intro i j ne
    have h := x i j
    rw [if_neg ne,sub_zero] at h
    rw [Fintype.card_fin,mul_one,one_mul]
    exact (mul_le_mul_of_nonneg_left h (by positivity : (0:ℚ) ≤ n)).trans
      (by linarith [y j])

theorem ratio_error (x : CloseId A ε) (y : CloseShift B ε)
    (p : P*A = B) (i j : Fin n) (M : ℚ) (h : ∀ k, |P i k| ≤ M) :
    |P i j - shiftFour i j| ≤ n*(M*ε) + ε := by
  have e : P i j - B i j =
      ∑ k, P i k * ((if k = j then 1 else 0)-A k j) := by
    rw [← p,Matrix.mul_apply]
    simp only [mul_sub,sum_sub_distrib,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,if_true]
  apply (abs_sub_le _ (B i j) _).trans
  apply add_le_add _ (y i j)
  rw [e]
  apply (abs_sum_le_sum_abs _ _).trans
  have z := sum_le_card_nsmul univ
    (fun k => |P i k * ((if k = j then 1 else 0)-A k j)|) (M*ε)
    (fun k _ => by
      dsimp only
      rw [abs_mul,abs_sub_comm]
      exact mul_le_mul (h k) (x k j) (abs_nonneg _) ((abs_nonneg _).trans (h k)))
  simpa using z

theorem ratio_bounds (x : CloseId A ε) (y : CloseShift B ε) (a : 0 ≤ ε)
    (b : (n:ℚ)*ε ≤ 1/4) (p : P*A = B) (i j : Fin n) :
    |P i j| ≤ 2 ∧ |P i j - shiftFour i j| ≤ 3*n*ε := by
  have v : (1:ℚ) ≤ n := by exact_mod_cast (show 1 ≤ n from Nat.zero_lt_of_lt i.isLt)
  have u : ε ≤ 1/4 := by nlinarith
  obtain ⟨k,_,h⟩ := exists_max_image univ (fun k => |P i k|) ⟨j,mem_univ _⟩
  have r := ratio_error x y p i k _ (fun l => h l (mem_univ l))
  have t : |shiftFour i k| ≤ 1 := by unfold shiftFour; split <;> norm_num
  have g : |P i k| ≤ 2 := by
    have l := abs_add_le (P i k-shiftFour i k) (shiftFour i k)
    rw [sub_add_cancel] at l
    nlinarith only [l,r,t,u,mul_le_mul_of_nonneg_right b (abs_nonneg (P i k))]
  have z : ∀ l, |P i l| ≤ 2 := fun l => (h l (mem_univ _)).trans g
  exact ⟨z j,(ratio_error x y p i j 2 z).trans (by nlinarith)⟩

end
end GraphCounts.BitLayer.OnePass.Cut
