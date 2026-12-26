import GraphCounts.LayerReadout

/-! Start with the compact schedule. Beyond a fixed cutoff advance
the cursor by exactly the number of free bits in each layer. -/
namespace GraphCounts.BitLayer.Compact
open Taper Triangle Finset

theorem wide_enough {d i : ℕ} (a : i < d) : d ≤ width d i := by
  have b : forced d i ≤ (i+1).choose 2 := Nat.choose_le_choose 2 (by omega)
  have g : 2*zeros d i + penalty d (i+1) ≤ (i+1)*(d+1) := by
    unfold zeros
    nlinarith only [b,two_choose (i+1),penalty_le a (Nat.succ_pos _),
      congrArg (· * (i+1)) (Nat.sub_add_cancel (show i+1 ≤ d from a))]
  have e := Nat.mul_le_mul_right (d+1+i)
    (show 1 ≤ d.size from Nat.size_pos.mpr (by omega))
  rw [one_mul] at e
  unfold width top sharpTop col ceiling
  omega

theorem many_bits (d : ℕ) : d^2 ≤ bits d := by
  have e := sum_le_sum (s := range d) (fun _ hi => wide_enough (mem_range.mp hi))
  rw [sum_const,card_range,smul_eq_mul] at e
  exact (pow_two d).trans_le e

namespace Dense

def overhead (D : ℕ) := base D - total D
def start (D d : ℕ) := if d < D then base d else total d + overhead D

variable {D d : ℕ}

theorem start_small (a : d ≤ D) : start D d = base d := by
  rcases a.eq_or_lt with rfl|l
  · rw [start,if_neg (by omega),overhead,Nat.add_sub_of_le (by unfold base; omega)]
  · exact if_pos l

theorem start_step (a : D ≤ d) : start D (d+1) = start D d + bits d := by
  rw [start,start,if_neg (by omega),if_neg (by omega),total,total,sum_range_succ]
  omega

theorem start_bounds (p : 2^24 ≤ D) (d : ℕ) :
    64*(d+1)^2 ≤ start D d ∧ start D d ≤ base d := by
  induction d with
  | zero =>
    rw [start_small (Nat.zero_le _)]
    exact ⟨base_ge _,le_rfl⟩
  | succ d ih =>
    by_cases a : d < D
    · rw [start_small a]
      exact ⟨base_ge _,le_rfl⟩
    rw [start_step (by omega)]
    have g := next d
    have w : 256 ≤ d := by omega
    constructor
    · nlinarith only [Nat.mul_le_mul_left d w,w,ih.1,many_bits d]
    · omega

theorem increasing (p : 2^24 ≤ D) : StrictMono (start D) := by
  apply strictMono_nat_of_lt_succ
  intro d
  by_cases e : d < D
  · rw [start_small e.le,start_small e]
    exact base_mono (Nat.lt_succ_self _)
  · rw [start_step (by omega)]
    have v : 0 < d := by omega
    have := (show 0 < d^2 by positivity).trans_le (many_bits d)
    omega

theorem length_bound (D d : ℕ) : start D d ≤ total d + base D := by
  unfold start
  split
  · rename_i e
    exact (base_mono e).le.trans (Nat.le_add_left _ _)
  · exact Nat.add_le_add_left (Nat.sub_le _ _) _

end Dense
end GraphCounts.BitLayer.Compact
