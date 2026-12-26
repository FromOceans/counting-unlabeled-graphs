import GraphCounts.PrimeRootPrior

/-! The same summation estimate with reciprocal scale bounds the
total exponent over all lengths. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset Decode
open scoped Classical
noncomputable section


open Real

variable {n i : ℕ} {K : ℝ}

def rootA (K : ℝ) (i : ℕ) := √K / √(i:ℝ)
def rootB (K : ℝ) (n i : ℕ) := √(K*i/n)
def rootRate (K : ℝ) (n i x : ℕ) := tiltPenalty (rootA K i) + 3*(rootB K n i)^2*x
def rootPrior (K : ℝ) (n i : ℕ) := prior (rootA K i) (rootB K n i)

theorem root_pair (v : 0 < n) (p : 0 < K) (q : 0 < i) :
    (rootA K i * rootB K n i)^2 = K^2 / n := by
  rw [rootA,rootB,mul_pow,div_pow,sq_sqrt p.le,sq_sqrt (by positivity),
    sq_sqrt (by positivity)]
  field_simp

theorem root_price (p : 0 < K) (q : 0 < i) :
    tiltPenalty (rootA K i) = 16*√K * rootWeight (1/√K) i := by
  have w : (rootA K i)^2 = K/i := by
    rw [rootA,div_pow,sq_sqrt p.le,sq_sqrt (by positivity)]
  rw [tiltPenalty,pow_succ,w,rootA,rootWeight,div_pow,sq_sqrt p.le,one_pow]
  field_simp; ring

theorem price_total (p : 0 < K) (n : ℕ) :
    ∑ i ∈ Icc 1 n, tiltPenalty (rootA K i) ≤ 64*K := by
  rw [sum_congr rfl (fun i w => root_price p (mem_Icc.mp w).1),← mul_sum]
  apply (mul_le_mul_of_nonneg_left (root_bound (by positivity : 0 < 1/√K) n)
    (by positivity : 0 ≤ 16*√K)).trans
  rw [one_div,div_inv_eq_mul]
  nlinarith [sq_sqrt p.le]

theorem rate_total (p : 0 < K) (v : 0 < n) (t : Nat.Partition n) :
    ∑ i ∈ Icc 1 n, rootRate K n i (t.parts.toList.count i) ≤ 67*K := by
  have e (i : ℕ) : 3*(rootB K n i)^2*t.parts.toList.count i =
      (3*K/n)*↑(t.parts.toList.count i * i) := by
    rw [rootB,sq_sqrt (by positivity),Nat.cast_mul]; ring
  unfold rootRate
  simp only [e]
  rw [sum_add_distrib,← mul_sum,← Nat.cast_sum,parts_mass,div_mul_cancel₀ _ (by positivity)]
  linarith [price_total p n]

end
end GraphCounts.BitLayer.OnePass.Cut
