import GraphCounts.PrimePowerMatrix

/-! Sharp dependence on the error for fixed n in the power model.
The lower bound is witnessed at the empty input. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset Decode
open scoped Classical
noncomputable section


variable {n : ℕ} {f : Fin n → ℕ → ℕ → ℚ} {x : Fin n → ℚ} {ε : ℚ}

theorem power_cancellation (v : 4 ≤ n) (p : PowerForm f x) (h : TestsWithin n ε f)
    (a : 0 ≤ ε) (z : (n:ℚ)*ε ≤ 1/4) :
    |productValue f n []| ≤ ε ∧ (1-ε)^2 ≤ contributions f [] ^ 2 * (3*n*ε)^n := by
  have y := h [] (by simp [OnMenu])
  simp only [List.sum_nil,if_neg (by omega : n ≠ 0),sub_zero] at y
  refine ⟨y,?_⟩
  let i : Fin n := ⟨n-1,by omega⟩
  have e : rowWeight i = n := by unfold rowWeight i; dsimp; split <;> omega
  have w : oneCol i = [] := by simp [oneCol,e]
  obtain ⟨j,_,m⟩ := exists_max_image univ (fun k => |x k|) ⟨i,mem_univ _⟩
  have u := (power_tables v p h).1 i i
  rw [if_pos rfl,abs_le] at u
  have r : 1 - ε ≤ contributions f [] * |x j|^n := by
    apply le_trans (show 1-ε ≤ (powerRows f * powerCols x) i i by linarith [u.1])
    apply (le_abs_self _).trans
    rw [Matrix.mul_apply,contributions,sum_mul]
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro k _
    simp only [powerRows,powerCols,Matrix.of_apply,w,e,abs_mul,abs_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (m k (mem_univ _)) _)
      (abs_nonneg _)
  have b : |x j|^2 ≤ 3*n*ε := by
    rw [sq_abs]
    exact (single_le_sum (f := fun k => x k^2) (fun k _ => sq_nonneg _) (mem_univ j)).trans
      (power_nodes v p h a z)
  have q : (1:ℚ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  apply (pow_le_pow_left₀ (by nlinarith : 0 ≤ 1-ε) r 2).trans
  rw [mul_pow,← pow_mul,mul_comm n 2,pow_mul]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) b n) (sq_nonneg _)

theorem power_attained (v : 3 ≤ n) :
    ∃ K : ℚ, 0 < K ∧ ∀ ε : ℚ, 0 < ε → ε ≤ 1 →
      ∃ (f : Fin n → ℕ → ℕ → ℚ) (x : Fin n → ℚ),
        PowerForm f x ∧ TestsWithin n ε f ∧
        ∀ L, OnMenu n L → (contributions f L)^2 * ε^n ≤ K := by
  obtain ⟨d,rfl⟩ : ∃ d, n = d+2 := ⟨n-2,by omega⟩
  let C := centerBound d
  have c : 1 ≤ C := center_one d
  have x : 0 < C := by linarith
  refine ⟨C^2*(4*C)^(d+2),by positivity,?_⟩
  intro ε p a
  obtain ⟨δ,h,l,t,u⟩ := reciprocal_scale c p a
  refine ⟨centerFactor d δ, _, center_power d δ, fun L r => (center_tests (by omega) h l L r).trans t,?_⟩
  intro L r
  let B := contributions (centerFactor d δ) L
  have y : 0 ≤ B := by unfold B contributions; positivity
  have z : B*δ^(d+2) ≤ C := center_cost h l r
  change B^2 * ε^(d+2) ≤ _
  calc
    _ ≤ B^2 * (δ^2*(4*C))^(d+2) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ p.le u _) (sq_nonneg _)
    _ = (B*δ^(d+2))^2*(4*C)^(d+2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) z _) (by positivity)


end
end GraphCounts.BitLayer.OnePass.Cut
