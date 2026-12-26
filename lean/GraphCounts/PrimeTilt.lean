import GraphCounts.PrimeEuler

/-! Dyadic prime windows. Giving p the smallest weight 2^j
with p ≤ 2^(j*e) tracks the size of a squarefree part. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset
noncomputable section
def ticket (e p : ℕ) := 2^(((p-1).size-1)/e+1)
def tiltCost (e b : ℕ) := loadSum (ticket e) (smallPrimes (2^b))

theorem ticket_ge {e : ℕ} (u : 0 < e) (p : ℕ) : p ≤ ticket e p ^ e := by
  let i := (p-1).size
  have t := Nat.lt_mul_div_succ (i-1) u
  rw [mul_comm] at t
  have a := Nat.lt_size_self (p-1)
  unfold ticket
  rw [← pow_mul]
  exact (show p ≤ 2^i by unfold i; omega).trans
    (Nat.pow_le_pow_right (by decide) (show i ≤ ((i-1)/e+1)*e by omega))

theorem ticket_le {e p q : ℕ} (u : 0 < e) (v : 0 < q) (h : p ≤ 2^(q*e)) :
    ticket e p ≤ 2^q := by
  have a : p-1 < 2^(q*e) := by
    have : 0 < (2:ℕ)^(q*e) := by positivity
    omega
  have b := Nat.size_le.mpr a
  have := Nat.mul_pos v u
  apply Nat.pow_le_pow_right (by decide : 0 < 2)
  exact (Nat.div_lt_iff_lt_mul u).mpr (by omega)

theorem charge_step {e q b : ℕ} (u : 0 < e) (l : 0 < b) (h : b < q*e) :
    tiltCost e (b+1) ≤ tiltCost e b + 4*2^q/(b : ℝ) := by
  have z : smallPrimes (2^b) ⊆ smallPrimes (2^(b+1)) := by
    intro p hp
    obtain ⟨v,g⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨range_mono (Nat.succ_le_succ
      (Nat.pow_le_pow_right (by decide) (Nat.le_succ b))) v,g⟩
  unfold tiltCost loadSum
  rw [← sum_sdiff z,add_comm]
  apply add_le_add_left
  change (∑ p ∈ shell b, (ticket e p : ℝ)/p) ≤ _
  have w : 0 < q := Nat.pos_of_mul_pos_right (Nat.zero_lt_of_lt h)
  apply (sum_le_card_nsmul _ _ ((2 : ℝ)^q/2^b) ?_).trans
  · rw [nsmul_eq_mul,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    have t : (b : ℝ)*(shell b).card ≤ 4*2^b := by exact_mod_cast shell_card b
    nlinarith only [mul_le_mul_of_nonneg_right t (show 0 ≤ (2:ℝ)^q by positivity)]
  · intro p hp
    obtain ⟨_,a,c⟩ := shell_bounds b hp
    have y := ticket_le u w (c.trans (Nat.pow_le_pow_right (by decide) h))
    exact div_le_div₀ (by positivity) (by exact_mod_cast y)
      (by positivity) (by exact_mod_cast a.le)

theorem charge_one {e : ℕ} : tiltCost e 1 ≤ 1 := by
  have z : smallPrimes 2 = {2} := by decide
  have a : ticket e 2 = 2 := by
    rw [ticket,show (2-1:ℕ).size-1 = 0 from Nat.sub_eq_zero_of_le (Nat.size_le.mpr (by decide)),Nat.zero_div]
    rfl
  norm_num [tiltCost,loadSum,z,a]

end
end GraphCounts.BitLayer.OnePass.Cut
