import GraphCounts.PrimeConstantError
import Mathlib.Data.Real.Sqrt

/-! Reciprocal square root weights control the price of trying all
replacement multiplicities at each length. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset Decode
open scoped Classical
noncomputable section


open Real

def tiltCount (k : ℕ) : ℝ := if k = 0 then 1 else √(k:ℝ)

theorem tilt_pos (k : ℕ) : 0 < tiltCount k := by
  unfold tiltCount
  split
  · norm_num
  next h => positivity

theorem inverse_step (m : ℕ) :
    1 / √((m:ℝ)+1) ≤ 2 * (√((m:ℝ)+1) - √(m:ℝ)) := by
  rw [div_le_iff₀ (by positivity)]
  nlinarith [Real.sq_sqrt (by positivity : 0 ≤ (m:ℝ)+1),
    Real.sq_sqrt (by positivity : 0 ≤ (m:ℝ)),sq_nonneg (√((m:ℝ)+1)-√(m:ℝ))]

theorem tilt_sum (m : ℕ) (p : 1 ≤ m) :
    ∑ k ∈ range (m+1), 1 / tiltCount k ≤ 2*√(m:ℝ) := by
  induction m,p using Nat.le_induction with
  | base => norm_num [sum_range_succ,tiltCount]
  | succ m h ih =>
    rw [sum_range_succ,show tiltCount (m+1) = √((m:ℝ)+1) by simp [tiltCount],Nat.cast_succ]
    linarith [inverse_step m]

theorem inverse_root_sum (n : ℕ) :
    ∑ i ∈ Icc 1 n, 1 / √(i:ℝ) ≤ 2*√(n:ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega),Nat.cast_succ]
    linarith [inverse_step n]

theorem inverse_square_sum (n : ℕ) :
    ∑ i ∈ Icc 1 n, 1 / (i:ℝ)^2 ≤ 2 - 2/((n:ℝ)+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega),Nat.cast_succ]
    have y : 1/((n:ℝ)+1)^2 ≤ 2/((n:ℝ)+1) - 2/((n:ℝ)+1+1) := by
      field_simp
      linarith
    linarith

def costEnvelope (n i x : ℕ) : ℝ :=
  2*√(n:ℝ)*(1/√(i:ℝ)) + ↑(x*i) + n*(1/(i:ℝ)^2)

theorem tilt_envelope (n i x : ℕ) (p : 0 < i) (q : i ≤ n) :
    ∑ k ∈ range (n/i+1), tiltCount x / tiltCount k ≤ costEnvelope n i x := by
  have t : 1 ≤ n/i := Nat.div_pos q p
  have g : 0 < (i:ℝ) := by positivity
  have b : √((n/i:ℕ):ℝ) ≤ √(n:ℝ)/√(i:ℝ) := by
    rw [← Real.sqrt_div (by positivity)]
    apply Real.sqrt_le_sqrt
    rw [le_div_iff₀ g]
    exact_mod_cast Nat.div_mul_le_self n i
  have l : tiltCount x ≤ 1 + √(x:ℝ) := by unfold tiltCount; split <;> linarith [sqrt_nonneg (x:ℝ)]
  have v : (∑ k ∈ range (n/i+1), tiltCount x / tiltCount k) =
      tiltCount x * ∑ k ∈ range (n/i+1), 1 / tiltCount k := by
    rw [mul_sum]; simp only [mul_one_div]
  rw [v]
  apply (mul_le_mul_of_nonneg_left (tilt_sum _ t) (tilt_pos x).le).trans
  apply (mul_le_mul l (mul_le_mul_of_nonneg_left b (by norm_num)) (by positivity)
    (by positivity)).trans
  have y := sq_nonneg (√(x:ℝ)*√(i:ℝ) - √(n:ℝ)/i)
  rw [sub_sq,mul_pow,div_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity)] at y
  have eq : √(i:ℝ) * (√(n:ℝ)/i) = √(n:ℝ)/√(i:ℝ) := by
    field_simp
    rw [Real.sq_sqrt g.le,mul_comm]
  unfold costEnvelope
  rw [Nat.cast_mul]
  simp only [div_eq_mul_inv] at y eq ⊢
  linarith only [y,congrArg (fun t => 2*√(x:ℝ)*t) eq]

end
end GraphCounts.BitLayer.OnePass.Cut
