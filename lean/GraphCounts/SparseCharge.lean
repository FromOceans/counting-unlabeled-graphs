import GraphCounts.SparseMarks

namespace GraphCounts.BitLayer.Sparse
open Real

theorem log_size {w M : ℕ} (e : 2*w ≤ M) : log (2*w : ℝ) ≤ (M.size:ℝ) := by
  by_cases hw : w = 0
  · simp [hw]
  have l : (2*w:ℝ) ≤ 2^M.size := by
    exact_mod_cast (e.trans (Nat.size_le.mp (le_refl M.size)).le)
  have h := log_le_log (by positivity) l
  rw [Real.log_pow] at h
  have a : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  exact h.trans (mul_le_of_le_one_right (by positivity) a)

theorem slack_charge {w t B m L : ℕ} (a : ℕ)
    (hb : B+1 ≤ (m+2)*L) (hl : log (2*w : ℝ) ≤ L) :
    a*slack w t B ≤ a + (a*a+t*(m+2))*L := by
  let x := (t:ℝ)*(B+1)
  let y := log (2*w:ℝ)
  have hx : 0 ≤ x := by unfold x; positivity
  have hy : 0 ≤ y := by
    by_cases h : w = 0
    · simp [y,h]
    exact le_trans (by norm_num) (log_width (by omega : 1 ≤ w))
  have u : x ≤ (t:ℝ)*(m+2)*L := by
    unfold x
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hb) (by positivity)
  have e : (a:ℝ)*(2*Real.sqrt (x*y)) ≤ (a:ℝ)*a*y+x := by
    rw [Real.sqrt_mul hx]
    nlinarith only [sq_nonneg ((a:ℝ)*Real.sqrt y-Real.sqrt x),
      sq_sqrt hx,congrArg (fun z : ℝ => (a:ℝ)^2*z) (sq_sqrt hy)]
  have c : (slack w t B:ℝ) ≤ 2*Real.sqrt (x*y)+1 :=
    (Nat.ceil_lt_add_one (by positivity : 0 ≤ 2*Real.sqrt (x*y))).le
  have f := mul_le_mul_of_nonneg_left c (by positivity : (0:ℝ) ≤ a)
  have g := mul_le_mul_of_nonneg_left hl (by positivity : (0:ℝ) ≤ (a:ℝ)*a)
  change (a:ℝ)*a*y ≤ _ at g
  have r : (a:ℝ)*slack w t B ≤ a+(a*a+(t:ℝ)*(m+2))*L := by linarith
  exact_mod_cast r

end GraphCounts.BitLayer.Sparse
