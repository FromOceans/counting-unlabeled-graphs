import GraphCounts.SparseInverse

namespace GraphCounts.BitLayer.Sparse
open Real

theorem log_mix {u x : ℝ} (hu : 0 ≤ u) (hv : u ≤ 1) (hx : 0 < x) :
    u * log x ≤ log (1-u+u*x) := by
  by_cases h : u = 0
  · simp [h]
  let z := 1-u+u*x
  have hz : 0 < z := add_pos_of_nonneg_of_pos (sub_nonneg.mpr hv)
    (mul_pos (lt_of_le_of_ne hu (Ne.symm h)) hx)
  have a := log_le_sub_one_of_pos (div_pos hx hz)
  rw [log_div hx.ne' hz.ne'] at a
  have b := log_le_sub_one_of_pos (inv_pos.mpr hz)
  rw [log_inv] at b
  have e : u*(x/z-1)+(1-u)*(z⁻¹-1) = 0 := by
    field_simp
    unfold z
    ring
  change u*log x ≤ log z
  linarith [mul_le_mul_of_nonneg_left a hu,mul_le_mul_of_nonneg_left b (sub_nonneg.mpr hv)]

theorem rate_log (B : ℕ) {v : ℝ} (hv : 0 ≤ v) :
    v - (B+1 : ℝ)*v^2 ≤ log (rate B (exp (-v))) := by
  have hr : exp (-v) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  have h := log_mix (pow_nonneg (exp_pos (-v)).le (B+1)) (pow_le_one₀ (exp_pos _).le hr)
    (exp_pos v)
  have e : 1 - exp (-v)^(B+1) + exp (-v)^(B+1)*exp v = rate B (exp (-v)) := by
    rw [pow_succ,mul_assoc,← exp_add,neg_add_cancel,exp_zero,rate]
    ring
  rw [log_exp,e] at h
  apply le_trans _ h
  rw [← exp_nat_mul,Nat.cast_add,Nat.cast_one]
  have u := mul_le_mul_of_nonneg_right (add_one_le_exp ((B+1:ℝ)*(-v))) hv
  linarith

theorem log_width {w : ℕ} (hw : 1 ≤ w) : (1:ℝ)/2 ≤ log (2*w : ℝ) := by
  have b := log_le_sub_one_of_pos (show 0 < (2:ℝ)⁻¹ by norm_num)
  rw [log_inv] at b
  have v : (1:ℝ) ≤ w := by exact_mod_cast hw
  exact le_trans (by linarith : (1:ℝ)/2 ≤ log 2) (log_le_log (by norm_num) (by linarith))

end GraphCounts.BitLayer.Sparse
