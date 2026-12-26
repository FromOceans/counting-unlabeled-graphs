import GraphCounts.PrimeStarMatch

/-! A telescoping majorant for a square-root singularity with a
rational tail. It will be used twice, for multiplicities and lengths. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset Decode
open scoped Classical
noncomputable section


open Real

def rootPartial (b : ℝ) (m : ℕ) := √(m:ℝ) / (1+b*√(m:ℝ))

def rootWeight (b : ℝ) (m : ℕ) := 1/(√(m:ℝ)*(1+b^2*m))

theorem root_step {b : ℝ} (h : 0 < b) (m : ℕ) :
    rootWeight b (m+1) ≤ 4*(rootPartial b (m+1)-rootPartial b m) := by
  let x := √(m:ℝ)
  let y := √((m:ℝ)+1)
  have u : 0 ≤ x := sqrt_nonneg _
  have v : 0 < y := by unfold y; positivity
  have w : x ≤ y := sqrt_le_sqrt (by linarith)
  have a : x^2 = (m:ℝ) := sq_sqrt (by positivity)
  have c : y^2 = (m:ℝ)+1 := sq_sqrt (by positivity)
  have g : 1 ≤ 2*y*(y-x) := by nlinarith [sq_nonneg (y-x)]
  have l : (1+b*y)*(1+b*x) ≤ 2*(1+b^2*((m:ℝ)+1)) := by
    apply (mul_le_mul_of_nonneg_left (show 1+b*x ≤ 1+b*y by nlinarith)
      (by positivity : 0 ≤ 1+b*y)).trans
    rw [← c]
    nlinarith only [sq_nonneg (1-b*y)]
  have e : rootPartial b (m+1)-rootPartial b m = (y-x)/((1+b*y)*(1+b*x)) := by
    unfold rootPartial
    rw [Nat.cast_succ]
    change y/(1+b*y)-x/(1+b*x) = _
    field_simp
    ring
  rw [e,rootWeight,Nat.cast_succ]
  change 1/(y*(1+b^2*((m:ℝ)+1))) ≤ _
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact l.trans (by linarith only [mul_le_mul_of_nonneg_right g (by positivity : 0 ≤ 2*(1+b^2*((m:ℝ)+1)))])

theorem root_bound {b : ℝ} (h : 0 < b) (m : ℕ) :
    ∑ i ∈ Icc 1 m, rootWeight b i ≤ 4/b := by
  have t (k : ℕ) : ∑ i ∈ Icc 1 k, rootWeight b i ≤ 4*rootPartial b k := by
    induction k with
    | zero => simp [rootPartial]
    | succ k ih =>
      rw [sum_Icc_succ_top (by omega)]
      linarith [root_step h k]
  apply (t m).trans
  rw [rootPartial,← mul_div_assoc,div_le_div_iff₀ (by positivity) h]
  linarith

end
end GraphCounts.BitLayer.OnePass.Cut
