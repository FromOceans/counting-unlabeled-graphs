import GraphCounts.PrimeRootSeries

/-! Convert local costs to exponentials whose exponents add over
lengths. The small-node and large-node estimates meet at one. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset Decode
open scoped Classical
noncomputable section


open Real

def tiltPenalty (a : ℝ) := 16*a^3/(1+a^2)

theorem penalty_exp {a : ℝ} (p : 0 < a) :
    1+4*a^3+4*a^4 ≤ exp (tiltPenalty a) := by
  by_cases y : a ≤ 1
  · have b : 4*a^3+4*a^4 ≤ tiltPenalty a := by
      apply le_trans (b := 8*a^3)
      · nlinarith only [mul_le_mul_of_nonneg_left y (by positivity : 0 ≤ a^3)]
      rw [tiltPenalty,le_div_iff₀ (by positivity)]
      nlinarith only [mul_le_mul_of_nonneg_left (show 1+a^2 ≤ 2 by nlinarith)
        (by positivity : 0 ≤ a^3)]
    linarith [Real.add_one_le_exp (tiltPenalty a)]
  · have g : 1+4*a^3+4*a^4 ≤ (a+1)^6 := by
      have t : 0 ≤ 6*a+15*a^2+16*a^3+11*a^4+6*a^5+a^6 := by positivity
      linarith only [t]
    apply (g.trans (pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp a) 6)).trans
    rw [← Real.exp_nat_mul,Real.exp_le_exp,tiltPenalty,le_div_iff₀ (by positivity)]
    norm_num
    nlinarith [mul_le_mul_of_nonneg_left (show 1 ≤ a^2 by nlinarith) p.le]

theorem local_exp {a u : ℝ} (p : 0 < a) :
    1+(u^2+4*a^2*u)*(1+u^2) ≤ exp (tiltPenalty a+3*u^2) := by
  calc
    _ ≤ (1+u^2)*(1+2*u^2+4*a^4) := by
      nlinarith only [mul_nonneg (sq_nonneg (u-2*a^2))
        (show 0 ≤ 1+u^2 by positivity),sq_nonneg u]
    _ ≤ (1+u^2)*((1+2*u^2)*(1+4*a^3+4*a^4)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith only [show 0 ≤ 4*a^3+8*u^2*a^3+8*u^2*a^4 by positivity]
    _ ≤ exp (u^2)*(exp (2*u^2)*exp (tiltPenalty a)) := by
      apply mul_le_mul (by linarith [add_one_le_exp (u^2)]) _ (by positivity) (by positivity)
      exact mul_le_mul (by linarith [add_one_le_exp (2*u^2)]) (penalty_exp p)
        (by positivity) (by positivity)
    _ = _ := by rw [← exp_add,← exp_add]; congr 1; ring

end
end GraphCounts.BitLayer.OnePass.Cut
