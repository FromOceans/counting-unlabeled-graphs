import GraphCounts.SparseLog

namespace GraphCounts.BitLayer.Sparse
open Real

theorem select_rate {w t B k : ℕ} (hw : 1 ≤ w) (ht : 0 < t) (hk : k ≤ t)
    (h : 4*(t:ℝ)*(B+1)*log (2*w) ≤ (k:ℝ)^2) :
    ∃ v : ℝ, 0 < v ∧ log (2*w) + t*(B+1)*v^2 ≤ k*v ∧
      log (2*w) < ((k:ℝ)-B)*v := by
  have l := log_width hw
  have tpos : 0 < (t:ℝ) := by exact_mod_cast ht
  have k0 : 0 ≤ (k:ℝ) := by positivity
  have kt : (k:ℝ) ≤ t := by exact_mod_cast hk
  have u : 2*(t:ℝ)*(B+1) ≤ (k:ℝ)^2 := by
    nlinarith only [h,mul_le_mul_of_nonneg_left l (show 0 ≤ 4*(t:ℝ)*(B+1) by positivity)]
  have a : 2*((B:ℝ)+1) ≤ k := by
    apply le_of_mul_le_mul_left _ tpos
    nlinarith only [u,mul_le_mul_of_nonneg_left kt k0]
  have kpos : 0 < (k:ℝ) := by linarith
  let v := (k:ℝ)/(2*t*(B+1))
  have pos : 0 < v := by unfold v; positivity
  have q : 2*t*(B+1)*v = k := by unfold v; field_simp
  have e : (t:ℝ)*(B+1)*v^2 = k*v/2 := by
    linarith only [congrArg (fun x : ℝ => x*v) q]
  have f : log (2*w : ℝ) ≤ k*v/2 := by
    apply le_of_mul_le_mul_left _ (show 0 < 4*(t:ℝ)*(B+1) by positivity)
    linarith only [h,congrArg (fun x : ℝ => x*k) q]
  refine ⟨v,pos,by linarith,?_⟩
  nlinarith only [f,mul_lt_mul_of_pos_right (show 2*(B:ℝ) < k by linarith) pos]

theorem analytic_cutoff {w t B k : ℕ} (hw : 1 ≤ w) (ht : 0 < t) (hk : k ≤ t)
    (h : 4*(t:ℝ)*(B+1)*log (2*w) ≤ (k:ℝ)^2) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ (w:ℝ)/(rate B r)^t + w*r^t/r^B < r^(t-k) := by
  obtain ⟨v,hv,u,y⟩ := select_rate hw ht hk h
  let r := exp (-v)
  have hr : 0 < r := exp_pos _
  have hr' : r ≤ 1 := exp_le_one_iff.mpr (by linarith)
  have lr : log r = -v := log_exp _
  have hp := rate_pos B hr hr'
  have p : 0 < (w:ℝ) := by exact_mod_cast (show 0 < w from hw)
  have l := rate_log B hv.le
  change _ ≤ log (rate B r) at l
  have a : 2*(w:ℝ) ≤ r^(t-k)*rate B r^t := by
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_mul (pow_ne_zero _ hr.ne') (pow_ne_zero _ hp.ne'),log_pow,log_pow,lr,Nat.cast_sub hk]
    linarith only [u,mul_le_mul_of_nonneg_left l (show 0 ≤ (t:ℝ) by positivity)]
  have b : 2*(w:ℝ)*r^t < r^(t-k)*r^B := by
    apply (log_lt_log_iff (by positivity) (by positivity)).mp
    rw [log_mul (by positivity) (by positivity),log_mul (pow_ne_zero _ hr.ne')
      (pow_ne_zero _ hr.ne'),log_pow,log_pow,log_pow,lr,Nat.cast_sub hk]
    linarith
  refine ⟨r,hr,hr',?_⟩
  have d := (div_le_iff₀ (pow_pos hp t)).mpr a
  have e := (div_lt_iff₀ (pow_pos hr B)).mpr b
  rw [mul_div_assoc] at d
  rw [mul_assoc,mul_div_assoc] at e
  linarith

end GraphCounts.BitLayer.Sparse
