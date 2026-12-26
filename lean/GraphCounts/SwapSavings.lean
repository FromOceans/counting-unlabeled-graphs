import GraphCounts.SwapWindow

/-! Count the bits removed from the right end of the system by
summing first over columns. -/
namespace GraphCounts.BitLayer.Taper
open Finset

def zerosSum (d : ℕ) := ∑ i ∈ range d, zeros d i

theorem zeros_step (d : ℕ) :
    zerosSum (d+2) = zerosSum d + d + ((d+2).choose 2 + (d+2)) + 1 := by
  have e (i : ℕ) : zeros (d+2) (i+1) = zeros d i + 1 := by
    unfold zeros forced
    rw [show 2*(i+1+1)-(d+2) = 2*(i+1)-d by omega]
    omega
  have u : zeros (d+2) 0 = 1 := by simp [zeros,forced,Nat.sub_eq_zero_of_le (show 2 ≤ d+2 by omega)]
  have v : zeros (d+2) (d+1) = (d+2).choose 2 + (d+2) := by
    unfold zeros forced
    rw [show 2*(d+1+1)-(d+2) = d+2 by omega]
  rw [zerosSum,zerosSum,sum_range_succ',sum_range_succ,v,u]
  simp only [e,sum_add_distrib,sum_const,card_range,smul_eq_mul,mul_one]

theorem zeros_bounds (d : ℕ) :
    d^3 ≤ 12*zerosSum d ∧ 12*zerosSum d ≤ d^3+8*d^2+5*d := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    match d with
    | 0 => decide
    | 1 => decide
    | k+2 =>
      obtain ⟨a,b⟩ := ih k (by omega)
      rw [zeros_step]
      constructor <;> nlinarith only [a,b,two_choose (k+2),Nat.zero_le k]

def fee (d t i : ℕ) :=
  if t ≤ i ∧ zeros d i < finish d t then rounds d t else 0

def spent (d i k : ℕ) := ∑ t ∈ range k, fee d t i
def cost (d : ℕ) := ∑ t ∈ range d, rounds d t * live d t
def slack (d : ℕ) := extra d + slope d + pad d

theorem row_sum {d t : ℕ} (a : t < d) :
    ∑ i ∈ range d, fee d t i = rounds d t * live d t := by
  have e : (∑ i ∈ range t, fee d t i) = 0 := by
    apply sum_eq_zero
    intro i hi
    exact if_neg (fun h => (not_le_of_gt (mem_range.mp hi)) h.1)
  have r := sum_range_add (fee d t) t (d-t)
  rw [Nat.add_sub_of_le a.le,e,zero_add] at r
  rw [r]
  simp only [fee,Nat.le_add_right,true_and,← sum_filter,sum_const,smul_eq_mul]
  exact Nat.mul_comm _ _

theorem by_column (d : ℕ) : cost d = ∑ i ∈ range d, spent d i (i+1) := by
  unfold cost spent
  have e := sum_congr (s₁ := range d) rfl (fun t ht => row_sum (mem_range.mp ht))
  rw [← e,sum_comm]
  apply sum_congr rfl
  intro i hi
  symm
  apply sum_subset (range_mono (show i+1 ≤ d from mem_range.mp hi))
  intro j _ hj
  exact if_neg (fun h => hj (mem_range.mpr (Nat.lt_succ_of_le h.1)))

theorem spending (d i k : ℕ) (a : k ≤ i+1) :
    beginAt d k ≤ spent d i k + zeros d i ∧
    (spent d i k = 0 ∨ spent d i k + zeros d i ≤ beginAt d k + k*pad d + slack d) := by
  induction k with
  | zero => simp [beginAt,spent]
  | succ k ih =>
    obtain ⟨l,u⟩ := ih (by omega)
    have ⟨s,v⟩ := duration d k
    have m : rounds d k ≤ slack d := by unfold slack; split at s <;> omega
    unfold finish at v
    have w : pad d ≤ rounds d k := by split at s <;> omega
    rw [spent,sum_range_succ,← spent,fee,if_congr (and_iff_right (show k ≤ i by omega)) rfl rfl,
      Nat.succ_mul]
    split
    · rename_i h
      unfold finish at h
      constructor
      · omega
      · right; omega
    · rename_i h
      unfold finish at h
      constructor
      · omega
      · rcases u with e|e
        · left; omega
        · right; omega

theorem cost_bounds (d : ℕ) :
    length d ≤ cost d + zerosSum d + d*(d*pad d) ∧
    cost d + zerosSum d ≤ length d + d*slack d := by
  have h (i : ℕ) (a : i < d) :
      let u := extra d + (pad d + slope d)*(i+1)
      u ≤ spent d i (i+1) + zeros d i + d*pad d ∧
      spent d i (i+1) + zeros d i ≤ u + slack d := by
    obtain ⟨l,r⟩ := spending d i (i+1) le_rfl
    rw [beginAt,if_neg (Nat.succ_ne_zero _)] at l r
    have := Nat.mul_le_mul_right (pad d) (show i+1 ≤ d from a)
    have := zeros_le a
    dsimp only
    rw [add_mul,Nat.mul_comm (pad d)]
    omega
  have e : (∑ i ∈ range d, (extra d + (pad d + slope d)*(i+1))) = length d := by
    have w : ∑ i ∈ range d, (i+1) = (d+1).choose 2 := by
      clear h
      induction d with
      | zero => decide
      | succ d ih =>
        rw [sum_range_succ,ih,Nat.choose_succ_succ (d+1) 1,Nat.choose_one_right,add_comm]
    rw [sum_add_distrib,sum_const,card_range,smul_eq_mul,← mul_sum,w,length,add_comm,
      Nat.mul_comm d]
  have l := sum_le_sum (s := range d) (fun i hi => (h i (mem_range.mp hi)).1)
  have u := sum_le_sum (s := range d) (fun i hi => (h i (mem_range.mp hi)).2)
  rw [e,sum_add_distrib,sum_add_distrib,sum_const,card_range,smul_eq_mul] at l
  rw [sum_add_distrib,sum_add_distrib,e,sum_const,card_range,smul_eq_mul] at u
  rw [by_column]
  exact ⟨l,u⟩

end GraphCounts.BitLayer.Taper
