import GraphCounts.PairCeiling
import GraphCounts.PrimeDual

/-! Transfer both extremal certificates to the actual Burnside coefficients. -/
namespace GraphCounts.BitLayer.Extremal
open Decode Finset Taper

noncomputable def family (d k : ℕ) :=
  (stratum (d+k) d).filter (fun p => moved p = univ)

theorem family_bound {d k t : ℕ} (u : Upper d k (2*(k.choose 2 + t + 1))) (a : 0 < k) :
    Short.reduced d (d+k) ≤ (family d k).card * 2^t := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos (skip d))
  rw [Short.factor,mul_left_comm,← pow_add]
  apply le_trans (b := ∑ _p ∈ family d k, 2^(skip d+t))
  · apply sum_le_sum
    intro p hp
    have e := (mem_filter.mp (mem_filter.mp hp).1).2
    obtain ⟨L,s,h,m,r⟩ := full_cycles p (mem_filter.mp hp).2
    rw [e] at m
    have w := u.energy_lt a h s (by omega)
    rw [normWeight,e,r]
    apply Nat.pow_le_pow_right (by decide)
    have j : skip d + (d+k).choose 2 = (d+k)*d + k.choose 2 := by
      unfold skip
      nlinarith only [two_choose (d+1),two_choose (d+k),two_choose k]
    omega
  · rw [sum_const,smul_eq_mul]

theorem length_bound {d k t : ℕ} (u : Upper d k (2*(k.choose 2 + t + 1)))
    (a : 0 < k) (b : k ≤ d) :
    Short.reduced d (d+k) < 2^(1+d.size*(d+k)+t) := by
  have r := (family d k).card_le_univ
  rw [Fintype.card_perm,Fintype.card_fin] at r
  have i := r.trans (paired (by omega : d+k ≤ 2*d))
  apply ((family_bound u a).trans (Nat.mul_le_mul_right (2^t) i)).trans_lt
  rw [← pow_add]
  exact Nat.pow_lt_pow_right (by decide) (by omega)

theorem window {d k z t : ℕ} {c : Dual d} (v : c.certifies k z)
    (u : Upper d k (2*(k.choose 2 + t + 1))) (a : 0 < k) (b : k ≤ d) :
    2^z ∣ Short.reduced d (d+k) ∧
    Short.reduced d (d+k) < 2^(1+d.size*(d+k)+t) :=
  ⟨c.divides v,length_bound u a b⟩

end GraphCounts.BitLayer.Extremal
