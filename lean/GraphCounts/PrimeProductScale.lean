import GraphCounts.PrimePhiEntropy
import GraphCounts.PrimeAffineProduct

/-! Uniform upper bound for the number of summands needed for
pointwise distortion 2^(floor(n^2/u)) on all valid partitions. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset Decode
open scoped Classical
noncomputable section

open Real

theorem phi_card_bits :
    ∃ C : ℕ, ∀ n b k : ℕ, 0 < k → b ≤ k^2 → (phiBall n b).card ≤ 2^(C*k) := by
  have p : 0 < log 2 := log_pos (by norm_num)
  obtain ⟨C,h⟩ := exists_nat_ge ((1+16*exp 6*log 2)/log 2)
  rw [div_le_iff₀ p] at h
  refine ⟨C,?_⟩
  intro n b k a l
  have t := phi_card_exp n a l
  have v : exp ((1+16*exp 6*log 2)*k) ≤ (2:ℝ)^(C*k) := by
    rw [← log_le_log_iff (exp_pos _) (by positivity),log_exp,log_pow,Nat.cast_mul,mul_right_comm (C:ℝ)]
    exact mul_le_mul_of_nonneg_right h (by positivity)
  exact_mod_cast t.trans v

theorem product_scale :
    ∃ C N : ℕ, ∀ u n : ℕ, N ≤ u → u ≤ n →
      (phiBall n (n/(n/u))).card ≤ 2^(C*u.sqrt) ∧
      ∀ L : List ℕ, (∀ i ∈ L, 0 < i ∧ i ≤ n) → L.sum = n →
        Near (n^2/u) (tensor n L []) (productTable n (n/u) (fun i => L.count i)) := by
  obtain ⟨c,h⟩ := phi_card_bits
  refine ⟨2*c,(4*c+3)^2,?_⟩
  intro u n l a
  have r : 4*c+3 ≤ u.sqrt := Nat.le_sqrt'.mpr l
  have v : u.sqrt^2 ≤ u := Nat.le_sqrt'.mp le_rfl
  have s : u < (u.sqrt+1)^2 := Nat.sqrt_lt'.mp (Nat.lt_succ_self _)
  have p : 0 < u := by nlinarith
  have z := Nat.div_pos a p
  have y : n/(n/u) ≤ 2*u := by
    have t := Nat.lt_mul_div_succ n p
    apply Nat.le_of_lt
    apply (Nat.div_lt_iff_lt_mul z).mpr
    nlinarith [Nat.mul_le_mul_left u z]
  have size : (phiBall n (n/(n/u))).card ≤ 2^(2*c*u.sqrt) := by
    rw [show 2*c*u.sqrt=c*(2*u.sqrt) by ring]
    exact h n _ _ (by omega) (by nlinarith)
  refine ⟨size,?_⟩
  intro L b f
  apply product_approx z b f size
  · apply (Nat.le_div_iff_mul_le p).mpr
    apply le_trans (Nat.mul_le_mul_right _ (Nat.div_le_self _ _))
    nlinarith only [Nat.mul_le_mul_right n (Nat.mul_div_le n u)]
  · have q : n ≤ n^2/u := (Nat.le_div_iff_mul_le p).mpr (by nlinarith)
    apply le_trans _ q
    nlinarith [Nat.mul_le_mul_right u.sqrt r,Nat.mul_div_le (n+1) 2]

end
end GraphCounts.BitLayer.OnePass.Cut
