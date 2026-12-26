import GraphCounts.PrimeLogWeight

/-! A uniform finite bound on the logarithm of the Euler product
with totient part costs. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset Decode
open scoped Classical
noncomputable section

open Real

theorem stretch_log {x g : ℝ} (p : 0 ≤ x) (l : 1 ≤ g) :
    log (1+g*x) ≤ g * log (1+x) := by
  have a : 0 < 1+x := by linarith
  have b : 0 < 1+g*x := by nlinarith
  have h := log_le_sub_one_of_pos (div_pos b a)
  rw [log_div b.ne' a.ne'] at h
  have s := log_le_sub_one_of_pos (inv_pos.mpr a)
  rw [log_inv] at s
  have z : (1+g*x)/(1+x)-1 = (g-1)*(1-(1+x)⁻¹) := by field_simp; ring
  rw [z] at h
  nlinarith [mul_le_mul_of_nonneg_left (show 1-(1+x)⁻¹ ≤ log (1+x) by linarith)
    (sub_nonneg.mpr l)]

theorem bump_phi (k i : ℕ) (p : 0 < i) :
    logBump k i.totient ≤ invPhiSq i * logBump k i := by
  have b : (0:ℝ) < i.totient := by exact_mod_cast Nat.totient_pos.mpr p
  have s : (i.totient:ℝ) ≤ i := by exact_mod_cast Nat.totient_le i
  have a : (1:ℝ) ≤ i/i.totient := (one_le_div b).mpr s
  have h : (1:ℝ) ≤ invPhiSq i := one_le_pow₀ a
  unfold logBump
  rw [show 2*((k:ℝ)/i.totient)^2 = invPhiSq i * (2*((k:ℝ)/i)^2) by
    unfold invPhiSq; have : (0:ℝ) < i := by positivity
    field_simp]
  exact stretch_log (by positivity) h

theorem log_phi_total (k n : ℕ) :
    (∑ i : Fin n, logBump k (i.val+1).totient) ≤ exp 6 * (16*k*log 2) := by
  rw [Fin.sum_univ_eq_sum_range (fun i => logBump k (i+1).totient)]
  apply le_trans (sum_le_sum (fun j _ => bump_phi k (j+1) (by omega)))
  apply le_trans _ (mul_le_mul_of_nonneg_left (bump_sum k n) (exp_pos _).le)
  apply phi_abel n (fun j => logBump k (j+1))
  · intro i _
    exact log_nonneg (le_add_of_nonneg_right (by positivity))
  · intro i j t _
    unfold logBump
    apply log_le_log (by positivity)
    have l : ((i+1:ℕ):ℝ) ≤ ↑(j+1) := by exact_mod_cast Nat.succ_le_succ t
    gcongr

end
end GraphCounts.BitLayer.OnePass.Cut
