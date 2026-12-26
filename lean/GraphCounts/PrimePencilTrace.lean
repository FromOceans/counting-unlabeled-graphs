import GraphCounts.PrimePencilError

/-! A shift has no two-cycles. Hence the trace of the square of
a nearby operator is small. Each rational diagonal parameter is
bounded separately by the sum of squares. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset Decode
open scoped Classical
noncomputable section


variable {n : ℕ} {A B P : SquareQ n} {ε : ℚ}

theorem sum_abs_cap (f : Fin n → ℚ) (C : ℚ) (h : ∀ i, |f i| ≤ C) :
    |∑ i, f i| ≤ n*C := by
  apply (abs_sum_le_sum_abs _ _).trans
  simpa using sum_le_card_nsmul univ (fun i => |f i|) C (fun i _ => h i)

theorem pencil_trace (x : CloseId A ε) (y : CloseShift B ε) (a : 0 ≤ ε)
    (b : (n:ℚ)*ε ≤ 1/4) (p : P*A = B) :
    (P*P).trace ≤ 6*(n:ℚ)^3*ε := by
  have m (i j : Fin n) : |P i j * P j i| ≤ 3*n*ε*2 := by
    have f := ratio_bounds x y a b p i j
    have g := ratio_bounds x y a b p j i
    rw [abs_mul]
    by_cases z : rowWeight i = rowWeight j+4
    · have k : shiftFour j i = 0 := if_neg (by omega)
      rw [k,sub_zero] at g
      rw [mul_comm]
      exact mul_le_mul g.2 f.1 (abs_nonneg _) (by positivity)
    · rw [show shiftFour i j = 0 from if_neg z,sub_zero] at f
      exact mul_le_mul f.2 g.1 (abs_nonneg _) (by positivity)
  have l (i : Fin n) : |(P*P) i i| ≤ n*(3*n*ε*2) := by
    rw [Matrix.mul_apply]
    exact sum_abs_cap _ _ (m i)
  apply le_trans (le_abs_self _)
  change |∑ i, (P*P) i i| ≤ _
  exact (sum_abs_cap _ _ l).trans_eq (by ring)

theorem pencil_squares {d : Fin n → ℚ}
    (x : CloseId A ε) (y : CloseShift B ε) (a : 0 ≤ ε)
    (b : (n:ℚ)*ε ≤ 1/4) (p : P*A = B) (t : (P*P).trace = ∑ j, d j ^ 2) (j : Fin n) :
    d j ^ 2 ≤ 6*(n:ℚ)^3*ε := by
  apply (single_le_sum (f := fun i => d i^2) (fun i _ => sq_nonneg _) (mem_univ j)).trans
  rw [← t]
  exact pencil_trace x y a b p

theorem row_inj : Function.Injective (@rowWeight n) := by
  intro i j e
  apply Fin.ext
  unfold rowWeight at e
  split_ifs at e <;> omega

theorem shift_step (i : Fin n) (k : ℕ) (f : Fin n → ℚ) {u : ℚ} (z : 0 ≤ u)
    (h : ∀ j, |f j - (if rowWeight j = 4*k then 1 else 0)| ≤ u) :
    |(∑ j, shiftFour i j * f j) - (if rowWeight i = 4*(k+1) then 1 else 0)| ≤ u := by
  by_cases e : ∃ j : Fin n, rowWeight i = rowWeight j+4
  · obtain ⟨j,r⟩ := e
    rw [sum_eq_single j]
    · have a : rowWeight i = 4*(k+1) ↔ rowWeight j = 4*k := by omega
      rw [show shiftFour i j = 1 from if_pos r,one_mul,if_congr a rfl rfl]
      exact h j
    · intro b _ ne
      have g : rowWeight i ≠ rowWeight b+4 := fun o => ne (row_inj (by omega))
      rw [show shiftFour i b = 0 from if_neg g,zero_mul]
    · simp
  · have a : rowWeight i ≠ 4*(k+1) := by
      intro q
      apply e
      have w : rowWeight i ≤ n := by unfold rowWeight; split <;> omega
      refine ⟨⟨4*k-1,by omega⟩,?_⟩
      rw [q]
      change 4*(k+1) = (if 4*k-1 = 0 then 0 else (4*k-1)+1)+4
      split <;> omega
    push_neg at e
    simp [shiftFour,e,a,z]

end
end GraphCounts.BitLayer.OnePass.Cut
