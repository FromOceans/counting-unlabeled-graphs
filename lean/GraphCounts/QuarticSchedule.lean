import GraphCounts.OneBitLift
import GraphCounts.Reduction

/-! Assign a different graph order to every requested bit. Each deficit
uses 4d²+1 blocks of 2d+1 consecutive orders. -/
namespace GraphCounts.BitLayer
open Finset

def height (d : ℕ) := 4*d^2+1
def base (d : ℕ) := 64*(d+1)^2 + 2*d^4
def origin (d h : ℕ) := base d + h*(2*d+1)
def order (d h j : ℕ) := origin d h + j
def position (d h j : ℕ) := cut (order d h j) d + h

theorem twice (d : ℕ) : 2*d ≤ 2^d := by
  induction d with
  | zero => decide
  | succ d ih =>
    cases d with
    | zero => decide
    | succ d => rw [pow_succ]; omega

theorem coeff_bound {d : ℕ} (hd : 1 ≤ d) (i : ℕ) (hi : i ≤ 2*d) :
    coeff d i < 2^height d := by
  have u : normalized (2*d) d ≤ 2^(4*d^2) := by
    apply exp_budget (estimates (2*d) (by omega)) (twice d)
    intro p hp
    rw [(mem_filter.mp hp).2]
    have e := orbit_bound p
    have b : E p + 2*d*d - (2*d).choose 2 ≤ 2*d*d := by omega
    nlinarith
  rw [expansion] at u
  have t := single_le_sum (f := fun k => (2*d).choose k * coeff d k)
    (fun _ _ => Nat.zero_le _) (mem_range.mpr (Nat.lt_succ_of_le hi))
  apply lt_of_le_of_lt ((Nat.le_mul_of_pos_left _ (Nat.choose_pos hi)).trans (t.trans u))
  exact Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)

theorem before_next {d h j : ℕ} (a : h < height d) (b : j ≤ 2*d) :
    order d h j < base (d+1) := by
  have t := Nat.mul_le_mul_right (2*d+1) (show h+1 ≤ height d from a)
  unfold order origin base
  unfold height at t
  nlinarith [Nat.zero_le (d^3)]

theorem base_mono : StrictMono base := by
  apply strictMono_nat_of_lt_succ
  intro d
  simpa [order,origin] using before_next (d := d) (h := 0) (j := 0)
    (by unfold height; omega) (by omega)

theorem distinct {d h j e r i : ℕ} (a : h < height d) (b : j ≤ 2*d)
    (c : r < height e) (v : i ≤ 2*e) (eq : order d h j = order e r i) :
    d = e ∧ h = r ∧ j = i := by
  have f : d = e := by
    rcases lt_trichotomy d e with u|u|u
    · have t := (before_next a b).trans_le (base_mono.monotone u)
      unfold order origin at eq t
      omega
    · exact u
    · have t := (before_next c v).trans_le (base_mono.monotone u)
      unfold order origin at eq t
      omega
  subst e
  unfold order origin at eq
  have g : h = r := by
    rcases lt_trichotomy h r with u|u|u
    · have t := Nat.mul_le_mul_right (2*d+1) (show h+1 ≤ r from u)
      rw [Nat.succ_mul] at t
      omega
    · exact u
    · have t := Nat.mul_le_mul_right (2*d+1) (show r+1 ≤ h from u)
      rw [Nat.succ_mul] at t
      omega
  subst r
  exact ⟨rfl,rfl,by omega⟩

theorem order_width {d h j : ℕ} (hd : 1 ≤ d) (a : h < height d) (b : j ≤ 2*d) :
    order d h j + 1 ≤ 2^(5*(d+1)) := by
  have u : d+1 ≤ 2^d := Nat.lt_two_pow_self
  calc
    _ ≤ base (d+1) := before_next a b
    _ ≤ 64*(d+1)^4 := by
      unfold base
      obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show d ≠ 0 by omega)
      nlinarith [Nat.zero_le (d^3),Nat.zero_le (d^4)]
    _ ≤ 2^6*(2^d)^4 := Nat.mul_le_mul_left 64 (Nat.pow_le_pow_left u 4)
    _ ≤ _ := by
      rw [← Nat.pow_mul,← Nat.pow_add]
      apply Nat.pow_le_pow_right (by decide)
      omega

end GraphCounts.BitLayer
