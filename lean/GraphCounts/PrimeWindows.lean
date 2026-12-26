import GraphCounts.PrimeTilt

/-! The first window costs logarithmically in its length. Later
windows contribute a geometric series with a reciprocal saving. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset
noncomputable section

theorem charge_interval {e q a c : ℕ} (u : 0 < e) (l : 0 < a) (h : a+c ≤ q*e) :
    tiltCost e (a+c) ≤ tiltCost e a + c*(4*2^q/(a : ℝ)) := by
  induction c with
  | zero => simp
  | succ c ih =>
    have t : 4*2^q/((a+c:ℕ) : ℝ) ≤ 4*2^q/(a : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (by exact_mod_cast Nat.le_add_right a c)
    apply (charge_step u (by omega : 0 < a+c) (by omega : a+c < q*e)).trans
    apply (add_le_add (ih (by omega)) t).trans
    push_cast
    exact le_of_eq (by ring)

theorem charge_initial {e : ℕ} (u : 0 < e) (r : ℕ) :
    tiltCost e (min e (2^r)) ≤ 1+8*(r : ℝ) := by
  induction r with
  | zero => simpa [min_eq_right (show 1 ≤ e from u)] using (charge_one (e := e))
  | succ r ih =>
    let a := min e (2^r)
    let b := min e (2^(r+1))
    have l : 0 < a := lt_min u (by positivity)
    have g : a ≤ b := min_le_min_left e (Nat.pow_le_pow_right (by decide) (by omega))
    have y : b ≤ 2*a := by unfold a b; rw [pow_succ]; omega
    have c := charge_interval (a := a) (q := 1) (c := b-a) u l (by
      rw [Nat.add_sub_of_le g,one_mul]; exact min_le_left _ _)
    rw [Nat.add_sub_of_le g] at c
    have f : ((b-a:ℕ) : ℝ)*(4*2^1/(a : ℝ)) ≤ 8 := by
      rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
      have s : ((b-a:ℕ) : ℝ) ≤ a := by exact_mod_cast (show b-a ≤ a by omega)
      linarith
    apply c.trans
    apply (add_le_add ih f).trans
    push_cast
    exact le_of_eq (by ring)

theorem charge_next {e q : ℕ} (u : 0 < e) (v : 0 < q) :
    tiltCost e ((q+1)*e) ≤ tiltCost e (q*e) + 4*2^(q+1)/(q : ℝ) := by
  rw [Nat.succ_mul]
  have z := charge_interval u (Nat.mul_pos v u)
    (show q*e+e ≤ (q+1)*e by rw [Nat.succ_mul])
  apply z.trans
  push_cast
  exact le_of_eq (by field_simp)

theorem charge_windows {e q : ℕ} (u : 0 < e) (v : 0 < q) :
    tiltCost e (q*e) ≤ 1 + 8*(e.size : ℝ) + 32*2^q/(q : ℝ) := by
  have z : tiltCost e (1*e) ≤ 1 + 8*(e.size : ℝ) := by
    simpa only [one_mul,min_eq_left (Nat.lt_size_self e).le] using charge_initial u e.size
  induction q, v using Nat.le_induction with
  | base => exact z.trans (le_add_of_nonneg_right (by positivity))
  | succ q v ih =>
    apply (charge_next u v).trans
    by_cases h : q = 1
    · subst q
      apply (add_le_add_right z _).trans
      norm_num
    have t : (2:ℝ) ≤ q := by exact_mod_cast (show 2 ≤ q by omega)
    apply (add_le_add_right ih _).trans
    rw [add_assoc]
    apply add_le_add_left
    push_cast
    rw [pow_succ]
    field_simp
    nlinarith

end
end GraphCounts.BitLayer.OnePass.Cut
