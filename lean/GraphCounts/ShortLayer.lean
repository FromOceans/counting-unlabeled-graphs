import GraphCounts.LayerValuation
import Mathlib.Data.Nat.Size

/-! Omit both the known zero suffix and the unused high positions.
The decoder now interpolates the quotient coefficient vector. -/
namespace GraphCounts.BitLayer
open Finset
namespace Short

def cap (d : ℕ) := min (height d) (d^2 + 2*d + (2*d).size*(2*d) + 1)
def width (d : ℕ) := cap d - skip d

theorem skip_lt (d : ℕ) : skip d < cap d := by
  unfold cap skip height
  have h := two_choose (d+1)
  apply lt_min <;> nlinarith [Nat.zero_le ((2*d).size*(2*d))]

theorem width_le (d : ℕ) : width d ≤ height d :=
  (Nat.sub_le _ _).trans (min_le_left _ _)

theorem short_bound {d : ℕ} (a : 1 ≤ d) (i : ℕ) (b : i ≤ 2*d) :
    coeff d i < 2^cap d := by
  unfold cap
  by_cases g : height d ≤ d^2 + 2*d + (2*d).size*(2*d) + 1
  · rw [min_eq_left g]
    exact coeff_bound a i b
  rw [min_eq_right (le_of_not_ge g)]
  have u : normalized (2*d) d ≤ 2^(d^2 + 2*d + (2*d).size*(2*d)) := by
    apply exp_budget (estimates (2*d) (by omega)) (Nat.size_le.mp (le_refl (2*d).size)).le
    intro p hp
    have e := orbit_ceiling p
    have v := (mem_filter.mp hp).2
    rw [v] at e ⊢
    omega
  rw [expansion] at u
  have t := single_le_sum (f := fun k => (2*d).choose k * coeff d k)
    (fun _ _ => Nat.zero_le _) (mem_range.mpr (Nat.lt_succ_of_le b))
  exact lt_of_le_of_lt ((Nat.le_mul_of_pos_left _ (Nat.choose_pos b)).trans (t.trans u))
    (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))

noncomputable def reduced (d i : ℕ) := coeff d i / 2^skip d

theorem factor (d i : ℕ) : 2^skip d * reduced d i = coeff d i :=
  Nat.mul_div_cancel' (coeff_factor d i)

theorem reduced_bound {d : ℕ} (a : 1 ≤ d) (i : ℕ) (b : i ≤ 2*d) :
    reduced d i < 2^width d := by
  apply Nat.lt_of_mul_lt_mul_left (a := 2^skip d)
  rw [factor,← pow_add,width,Nat.add_sub_of_le (skip_lt d).le]
  exact short_bound a i b

theorem eval_eq (d n : ℕ) :
    2^skip d * binEval (reduced d) (2*d) n = normalized n d := by
  rw [expansion,binEval,binEval,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [Nat.mul_left_comm,factor]

theorem shifted {d n h : ℕ} (a : 1 ≤ d) (b : 64*(d+1)^2 ≤ n)
    (u : n+1 ≤ 2^(5*(d+1))) (v : h < width d) :
    bit (n.factorial * GraphCounts.a n) (cut n d + (skip d + h)) =
      bit (binEval (reduced d) (2*d) n) h := by
  have e : skip d + h < n := by
    have l : skip d + h < cap d := by unfold width at v; omega
    have k : cap d ≤ height d := min_le_left _ _
    unfold height at k
    nlinarith
  have r := low_bit (n.factorial * GraphCounts.a n / 2^cut n d) e
  rw [sample_wide a b u,← eval_eq] at r
  unfold bit at r ⊢
  rw [pow_add (2 : ℕ) (skip d) h,Nat.mul_div_mul_left _ _ (Nat.two_pow_pos _),
    Nat.div_div_eq_div_mul,← pow_add,← pow_add] at r
  exact r.symm

end Short
end GraphCounts.BitLayer
