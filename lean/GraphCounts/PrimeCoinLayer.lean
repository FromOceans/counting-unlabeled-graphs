import GraphCounts.PrimeCoinShift

/-! Compare two integer weight levels of a translated fair walk.
Different components may use different steps if all divide one shift. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset Decode
open scoped Classical
noncomputable section


open Real

variable {M c h r n Δ : ℕ} {a : ℝ}

def coinLayer (M c h n : ℕ) :=
  if c ≤ n ∧ h ∣ n-c then fairAtom M ((n-c)/h) else 0

theorem coin_layer_nonneg (M c h n : ℕ) : 0 ≤ coinLayer M c h n := by
  unfold coinLayer fairAtom
  split <;> positivity

theorem coin_layer_eq (M c : ℕ) (p : 0 < h) (x : ℕ) :
    coinLayer M c h (c+h*x) = fairAtom M x := by
  rw [coinLayer,if_pos ⟨by omega,by rw [Nat.add_sub_cancel_left]; exact dvd_mul_right _ _⟩,
    Nat.add_sub_cancel_left,Nat.mul_div_cancel_left _ p]

theorem coin_level_shift (u : 0 < a) (b : a ≤ 1/4) (p : 0 < h)
    (d : h ∣ Δ) (t : 2*(Δ:ℝ) ≤ a*M) (c n : ℕ) :
    coinLayer M c h n ≤ exp (8*a*Δ) * coinLayer M c h (n-Δ) + exp (-(a^2)*M/8) := by
  obtain ⟨r,e⟩ := d
  have l : r ≤ Δ := by rw [e]; exact Nat.le_mul_of_pos_left _ p
  have g : (r:ℝ) ≤ Δ := by exact_mod_cast l
  have w := coin_layer_nonneg M c h (n-Δ)
  by_cases k : c ≤ n ∧ h ∣ n-c
  · obtain ⟨x,y⟩ := k.2
    have z : n = c+h*x := by omega
    conv_lhs => rw [z,coin_layer_eq M c p]
    apply (coin_translate u b (by linarith : 2*(r:ℝ) ≤ a*M) x).trans
    refine add_le_add ?_ le_rfl
    apply mul_le_mul (exp_le_exp.mpr (mul_le_mul_of_nonneg_left g (by positivity))) _
      (by unfold fairAtom; split <;> positivity) (exp_pos _).le
    split
    next q =>
      have i : n-Δ = c+h*(x-r) := by
        rw [Nat.mul_sub]
        have := Nat.mul_le_mul_left h q
        omega
      rw [i,coin_layer_eq M c p]
    next => exact w
  · rw [coinLayer,if_neg k]
    exact add_nonneg (mul_nonneg (exp_pos _).le w) (exp_pos _).le

end
end GraphCounts.BitLayer.OnePass.Cut
