import GraphCounts.QuarticDecode

/-! Tangent and secant estimates for the normalized orbit exponent.
Averaging over the cyclic group gives a common divisor of every
coefficient and a smaller bound on the remaining bits. -/
namespace GraphCounts.BitLayer
open Finset
variable {n : ℕ}

theorem tangent (p : PermN n) (d : ℕ) :
    2*n.choose 2 + (2*d+1)*(moved p).card ≤
    2*(stable p).card + 2*n*(moved p).card + d^2 := by
  have h := moving_split p
  have h₁ := congrArg (fun i => i * (stays p).card) h
  have h₂ := congrArg (fun i => i * (moved p).card) h
  have h₃ := congrArg (fun i => i * n) h
  dsimp only at h₁ h₂ h₃
  nlinarith [(stable_bounds p).1,two_choose n,two_choose (stays p).card,
    sq_nonneg ((moved p).card - d : ℤ)]

theorem secant (p : PermN n) (d : ℕ) (b : (moved p).card ≤ 2*d) :
    2*(stable p).card + 2*n*(moved p).card ≤
    2*n.choose 2 + (2*d+3)*(moved p).card := by
  have h := moving_split p
  have h₁ := congrArg (fun i => i * (stays p).card) h
  have h₂ := congrArg (fun i => i * (moved p).card) h
  have h₃ := congrArg (fun i => i * n) h
  dsimp only at h₁ h₂ h₃
  nlinarith [(stable_bounds p).2,two_choose n,two_choose (stays p).card,
    Nat.mul_le_mul_right (moved p).card b]

def skip (d : ℕ) := (d+1).choose 2

theorem orbit_floor (p : PermN n) :
    n.choose 2 + skip (deficit p) ≤ E p + n*deficit p := by
  have h := sum_le_sum (s := (univ : Finset (Cyc p)))
    (fun q _ => tangent q.val (deficit p))
  simp only [sum_add_distrib,← mul_sum,avg_edges,avg_moved,sum_const,card_univ,smul_eq_mul] at h
  apply Nat.le_of_mul_le_mul_right _ (Fintype.card_pos (α := Cyc p))
  unfold skip
  have t := congrArg (fun i => i * Fintype.card (Cyc p)) (two_choose (deficit p+1))
  dsimp only at t
  nlinarith only [h,t]

theorem orbit_ceiling (p : PermN n) :
    E p + n*deficit p ≤ n.choose 2 + (deficit p)^2 + 2*deficit p := by
  have h := sum_le_sum (s := (univ : Finset (Cyc p)))
    (fun q _ => secant q.val (deficit p) ((card_le_card (moved_sub p q)).trans (support_le p)))
  simp only [sum_add_distrib,← mul_sum,avg_edges,avg_moved,sum_const,card_univ,smul_eq_mul] at h
  apply Nat.le_of_mul_le_mul_right _ (Fintype.card_pos (α := Cyc p))
  nlinarith only [h,Nat.zero_le (deficit p * Fintype.card (Cyc p))]

theorem coeff_factor (d i : ℕ) : 2^skip d ∣ coeff d i := by
  apply dvd_sum
  intro p hp
  have v := orbit_floor p
  have g := (mem_filter.mp (mem_filter.mp hp).1).2
  rw [g] at v
  unfold normWeight
  rw [g]
  exact Nat.pow_dvd_pow 2 (by omega)

end GraphCounts.BitLayer
