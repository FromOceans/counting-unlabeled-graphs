import GraphCounts.PrimePowerForm

/-! The weight table and its translate by two use the same matrices
of coefficients and powers. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset Decode
open scoped Classical
noncomputable section


variable {n : ℕ} {f : Fin n → ℕ → ℕ → ℚ} {x : Fin n → ℚ} {ε : ℚ}

def powerRows (f : Fin n → ℕ → ℕ → ℚ) : SquareQ n :=
  Matrix.of fun i r => localProd f (Icc 1 n) (oneCol i) r

def powerCols (x : Fin n → ℚ) : SquareQ n :=
  Matrix.of fun r j => x r ^ rowWeight j

theorem power_term (v : 4 ≤ n) (p : PowerForm f x) (i j r : Fin n)
    {z : ℕ} (a : z ≤ 1) :
    localProd f (Icc 1 n) (twoProbe i j z) r =
      powerRows f i r * x r ^ (rowWeight j + 2*z) := by
  rw [← two_rest v,restWeight,← prod_pow_eq_pow_sum]
  unfold powerRows
  rw [Matrix.of_apply,localProd,localProd,← prod_mul_distrib]
  apply prod_congr rfl
  intro t w
  by_cases u : t = 1
  · subst t; simp [two_ones,oneCol]
  have m : (oneCol i).count t = 0 := by simp [oneCol,List.count_replicate,Ne.symm u]
  obtain ⟨l,h⟩ := mem_Icc.mp w
  rw [m,if_neg u,p r t _ (by omega) h (two_bound v i j a t w)]

theorem power_tables (v : 4 ≤ n) (p : PowerForm f x) (h : TestsWithin n ε f) :
    CloseId (powerRows f * powerCols x) ε ∧
    ∀ i j, |(powerRows f * Matrix.diagonal (fun r => x r ^ 2) * powerCols x) i j -
      stepTwo i j| ≤ ε := by
  have y (i j : Fin n) (z : ℕ) (a : z ≤ 1) :
      |(∑ r, powerRows f i r * x r ^ (rowWeight j + 2*z)) -
        (if rowWeight i = rowWeight j + 2*z then 1 else 0)| ≤ ε := by
    have g := h _ (two_menu v i j z)
    simp only [two_weight] at g
    change |(∑ r, localProd f (Icc 1 n) (twoProbe i j z) r) - _| ≤ _ at g
    simpa only [power_term v p i j _ a] using g
  constructor
  · intro i j
    simpa only [Matrix.mul_apply,powerCols,Matrix.of_apply,mul_zero,add_zero,
      row_inj.eq_iff] using y i j 0 (by decide)
  · intro i j
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal,powerCols,Matrix.of_apply,stepTwo]
    have g := y i j 1 le_rfl
    have eq (r : Fin n) : x r ^ (rowWeight j + 2) = x r ^ 2 * x r ^ rowWeight j := by
      rw [pow_add,mul_comm]
    simpa only [mul_one,eq,← mul_assoc] using g

theorem power_nodes (v : 4 ≤ n) (p : PowerForm f x) (h : TestsWithin n ε f)
    (a : 0 ≤ ε) (z : (n:ℚ)*ε ≤ 1/4) :
    ∑ r, x r ^ 2 ≤ 3*n*ε := by
  obtain ⟨b,c⟩ := power_tables v p h
  obtain ⟨P,g,t⟩ := two_ratio (U := powerRows f) (V := powerCols x)
    (x := x) rfl rfl (id_rank (by omega) b a z)
  rw [← t]
  exact step_two_trace b c a z g

end
end GraphCounts.BitLayer.OnePass.Cut
