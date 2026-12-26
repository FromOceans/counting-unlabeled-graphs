import GraphCounts.PrimeAffine

/-! Sum positive tangents. Only one is needed for the lower estimate. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset Decode
open scoped Classical
noncomputable section

variable {n q b e : ℕ} {L : List ℕ}

def tangentTerm (q : ℕ) (z x : Point n) : ℚ :=
  2^tiltDot q z x / 2^(tangentCost q z / 2)

def tangentSum (q : ℕ) (x : Point n) : ℚ :=
  ∑ z ∈ phiBall n (n/q), tangentTerm q z x

theorem tangent_near (a : 0 < q) (h : ∀ i ∈ L, 0 < i ∧ i ≤ n) (y : L.sum = n)
    (size : (phiBall n (n/q)).card ≤ 2^b)
    (lo : q*n/2 ≤ e) (hi : b+(n+1)/2 ≤ e) :
    Near e (2^energy L) (tangentSum q (profileList n L)) := by
  let x := profileList n L
  let z := quantize q x
  let S := phiBall n (n/q)
  have p (t : Point n) : 0 ≤ tangentTerm q t x := by unfold tangentTerm; positivity
  have u : z ∈ S := quantize_mem a x ((charge_exact h).trans y)
  have l : energy L + tangentCost q z/2 ≤ e + tiltDot q z x :=
    (tangent_below a h y).trans (Nat.add_le_add_right lo _)
  constructor
  · apply le_trans _ (mul_le_mul_of_nonneg_left
      (single_le_sum (f := fun t => tangentTerm q t x) (fun t _ => p t) u)
      (show (0:ℚ) ≤ 2^e by positivity))
    change (2:ℚ)^energy L ≤ 2^e * tangentTerm q z x
    rw [tangentTerm,← mul_div_assoc,le_div_iff₀ (by positivity),← pow_add,← pow_add]
    exact pow_le_pow_right₀ (by norm_num) l
  · have v : 0 ≤ tangentSum q (profileList n L) := sum_nonneg (fun t _ => p t)
    rw [abs_of_nonneg v]
    have cap (t : Point n) : tangentTerm q t x ≤ 2^(energy L+(n+1)/2) := by
      rw [tangentTerm,div_le_iff₀ (by positivity),← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (tangent_above q t h y)
    have k := sum_le_card_nsmul S (fun t => tangentTerm q t x) _ (fun t _ => cap t)
    rw [nsmul_eq_mul] at k
    have c : (S.card : ℚ) ≤ 2^b := by exact_mod_cast size
    apply le_trans k
    apply le_trans (mul_le_mul_of_nonneg_right c (by positivity))
    rw [← pow_add,← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem near_scale {x y c : ℚ} (h : Near e x y) (p : 0 ≤ c) : Near e (c*x) (c*y) := by
  constructor
  · rw [mul_left_comm (2^e)]
    exact mul_le_mul_of_nonneg_left h.1 p
  · rw [abs_mul,abs_of_nonneg p,mul_left_comm (2^e)]
    exact mul_le_mul_of_nonneg_left h.2 p

end
end GraphCounts.BitLayer.OnePass.Cut
