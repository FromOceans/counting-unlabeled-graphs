import GraphCounts.PrimeWindowCost

/-! Losing the signs of the completed coordinates gives two binomial
coefficients. Their ratio to the cost of prescribing the two prefixes
has a simple bound with no appeal to Stirling's formula. -/
namespace GraphCounts.BitLayer.OnePass.Cut

theorem shift_one {p b r : ℕ} (h : p ≤ b+r) (i : ℕ) :
    (↑(p+i+1) : ℝ) ≤ Real.exp (r / ((b:ℝ)+1)) * ↑(b+i+1) := by
  apply le_trans _ (mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (by positivity))
  have e : (p:ℝ) ≤ b+r := by exact_mod_cast h
  push_cast
  rw [add_mul,div_mul_eq_mul_div,one_mul]
  have l : (r:ℝ) ≤ r * (b+i+1) / ((b:ℝ)+1) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  linarith

theorem shift_product {p b r : ℕ} (h : p ≤ b+r) (s : ℕ) :
    ((p+s).factorial : ℝ)*b.factorial ≤
      Real.exp (s*(r/((b:ℝ)+1))) * p.factorial * (b+s).factorial := by
  induction s with
  | zero => simp
  | succ i ih =>
    rw [← add_assoc p,← add_assoc b,Nat.factorial_succ,Nat.factorial_succ,
      Nat.cast_mul,Nat.cast_mul,Nat.cast_succ (n := i),add_mul,one_mul,Real.exp_add]
    apply le_trans _ (le_of_eq (show
      Real.exp (r/((b:ℝ)+1)) * ↑(b+i+1) *
      (Real.exp (i*(r/((b:ℝ)+1))) * p.factorial * (b+i).factorial) = _ by ring))
    rw [mul_assoc]
    exact mul_le_mul (shift_one h i) ih (by positivity) (by positivity)

theorem shift_bound {p b s r E : ℕ} (h : p ≤ b+r) (l : s ≤ r)
    (u : r*r ≤ E*(b+1)) :
    (p+s).factorial*b.factorial ≤ 2^(2*E)*(p.factorial*(b+s).factorial) := by
  have a : (s:ℝ)*r ≤ E*((b:ℝ)+1) := by
    exact_mod_cast (Nat.mul_le_mul_right r l).trans u
  have t : (s:ℝ)*(r/((b:ℝ)+1)) ≤ E := by
    rwa [← mul_div_assoc,div_le_iff₀ (by positivity)]
  have v := exp_budget _ (2*E) (by push_cast; exact mul_le_mul_of_nonneg_left t (by norm_num))
  have z := (shift_product h s).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right v (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
  rw [mul_assoc (2^(2*E):ℝ)] at z
  exact_mod_cast z

theorem factorial_ratio {a b c d r E : ℕ}
    (x : a ≤ b+r) (y : b ≤ a+r) (u : c ≤ d+r) (v : d ≤ c+r)
    (l : r*r ≤ E*(min (a+d) (b+c)+1)) :
    (a+d).factorial*(b+c).factorial ≤
      2^(2*E)*((a+c).factorial*(b+d).factorial) := by
  rcases le_total c d with z|z
  · obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le z
    rw [← add_assoc,← add_assoc b]
    exact shift_bound (by omega : a+c ≤ b+c+r) (by omega)
      (l.trans (Nat.mul_le_mul_left _ (by omega)))
  · obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le z
    rw [mul_comm (a+d).factorial,mul_comm (a+(d+s)).factorial,
      ← add_assoc,← add_assoc a]
    exact shift_bound (by omega : b+d ≤ a+d+r) (by omega)
      (l.trans (Nat.mul_le_mul_left _ (by omega)))

end GraphCounts.BitLayer.OnePass.Cut
