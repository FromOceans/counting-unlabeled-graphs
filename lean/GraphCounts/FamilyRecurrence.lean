import GraphCounts.MarkedPart

/-! A recurrence for fixed-point-free permutations with k cycles.
The first sum conditions on the size of the complement of a marked
cycle. Consecutive sums then give the two-term recurrence. -/
namespace GraphCounts.BitLayer.Extremal
open Finset

theorem mass_sum (s k : ℕ) :
    mass (s+1) (k+1) = ∑ r ∈ range s, s.factorial / r.factorial * mass r k := by
  apply Nat.eq_of_mul_eq_mul_left (Nat.succ_pos s)
  rw [← sum_range_reflect (fun r => s.factorial / r.factorial * mass r k),mul_sum]
  conv_lhs => unfold mass
  rw [mul_sum]
  calc
    _ = ∑ P ∈ shapes (s+1) (k+1), ∑ j ∈ range s,
        (classOf P).card * ((j+2)*P.parts.count (j+2)) := by
      apply sum_congr rfl
      intro P h
      rw [← mul_sum,mul_comm]
      have t := count_mass P (mem_filter.mp h).2.2
      rw [Nat.add_sub_cancel] at t
      rw [t]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro j hj
      have a := mem_range.mp hj
      have e : j+2+(s-1-j) = s+1 := by omega
      rw [part_sum e (by omega) k,Nat.factorial_succ,
        Nat.mul_div_assoc _ (Nat.factorial_dvd_factorial (by omega : s-1-j ≤ s)),mul_assoc]

theorem mass_step (s k : ℕ) :
    mass (s+2) (k+1) = (s+1)*(mass (s+1) (k+1)+mass s k) := by
  rw [mass_sum (s+1),mass_sum s,sum_range_succ,Nat.factorial_succ,
    Nat.mul_div_cancel _ (Nat.factorial_pos s),mul_add,mul_sum]
  congr 1
  apply sum_congr rfl
  intro r hr
  have a := mem_range.mp hr
  rw [Nat.mul_div_assoc _ (Nat.factorial_dvd_factorial a.le),mul_assoc]

theorem mass_zero : mass 0 0 = 1 := by
  have t : family 0 0 = univ := by
    ext p
    have e : moved p = univ := by ext i; exact Fin.elim0 i
    simp [family,stratum,deficit,e]
  have h := family_eq_mass 0 0
  rw [t,card_univ,Fintype.card_perm,Fintype.card_fin] at h
  exact h.symm

theorem mass_empty (k : ℕ) : mass 0 (k+1) = 0 := by
  apply sum_eq_zero
  intro P h
  have c := (mem_filter.mp h).2.1
  obtain ⟨x,hx⟩ := Multiset.card_pos_iff_exists_mem.mp (show 0 < P.parts.card by omega)
  have g := Multiset.le_sum_of_mem hx
  rw [P.parts_sum] at g
  have := P.parts_pos hx
  omega

theorem mass_none (s : ℕ) : mass (s+1) 0 = 0 := by
  apply sum_eq_zero
  intro P h
  have e := P.parts_sum
  rw [Multiset.card_eq_zero.mp (mem_filter.mp h).2.1,Multiset.sum_zero] at e
  omega

def deranged : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _+1 => 0
  | _+1, 0 => 0
  | 1, _+1 => 0
  | s+2, k+1 => (s+1)*(deranged (s+1) (k+1)+deranged s k)

theorem deranged_eq (s k : ℕ) : deranged s k = mass s k := by
  induction s using Nat.strong_induction_on generalizing k with
  | h s ih =>
    match s,k with
    | 0,0 => exact mass_zero.symm
    | 0,k+1 => exact (mass_empty k).symm
    | s+1,0 => rw [deranged,mass_none]
    | 1,k+1 => simp [deranged,mass_sum 0 k]
    | s+2,k+1 => rw [deranged,mass_step,ih _ (by omega),ih s (by omega)]

theorem family_card (d k : ℕ) : (family d k).card = deranged (d+k) k := by
  rw [family_eq_mass,deranged_eq]

end GraphCounts.BitLayer.Extremal
