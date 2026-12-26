import GraphCounts.ExcessLoss

/-! Split a coefficient at a prescribed exponent. A short description
of all terms above the cutoff is sufficient in the high cycle-count regime. -/
namespace GraphCounts.BitLayer.Excess
noncomputable section
open Finset Decode
open Extremal (family familySize maxExponent)

def exponent {d k : ℕ} (p : PermN (d+k)) := E p - k.choose 2

theorem full_list {d k : ℕ} {p : PermN (d+k)} (a : p ∈ family d k) :
    ∃ L : List ℕ, (∀ x ∈ L, 2 ≤ x) ∧ L.length = k ∧
      L.sum = d+k ∧ E p = energy L := by
  have m := (mem_filter.mp (mem_filter.mp a).1).2
  obtain ⟨L,s,h,u,w⟩ := Taper.full_cycles p (mem_filter.mp a).2
  exact ⟨L,h,by omega,s,w⟩

theorem reduced_sum (d k : ℕ) :
    Short.reduced d (d+k) = ∑ p ∈ family d k, 2^(exponent (d := d) (k := k) p) := by
  apply Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos (skip d))
  rw [Short.factor,mul_sum]
  apply sum_congr rfl
  intro p hp
  have m := (mem_filter.mp (mem_filter.mp hp).1).2
  have h := orbit_floor p
  have e : skip d + (d+k).choose 2 = (d+k)*d + k.choose 2 := by
    unfold skip
    nlinarith only [two_choose (d+1),two_choose (d+k),two_choose k]
  rw [m] at h
  rw [normWeight,m,exponent,← pow_add]
  congr 1
  omega

def high (d k t : ℕ) :=
  ∑ p ∈ family d k, if t < exponent (d := d) (k := k) p then
    2^(exponent (d := d) (k := k) p) else 0

theorem split_at (d k t : ℕ) :
    ∃ R < 2^((familySize d k).size+t), Short.reduced d (d+k) = high d k t + R := by
  let f := fun p : PermN (d+k) =>
    if t < exponent (d := d) (k := k) p then 0 else 2^(exponent (d := d) (k := k) p)
  refine ⟨∑ p ∈ family d k, f p,?_,?_⟩
  · have b : (∑ p ∈ family d k, f p) ≤ ∑ _p ∈ family d k, 2^t := by
      apply sum_le_sum
      intro p _
      unfold f
      split
      · exact Nat.zero_le _
      · exact Nat.pow_le_pow_right (by decide) (by omega)
    rw [sum_const,smul_eq_mul] at b
    rw [Extremal.size_ok,pow_add]
    exact b.trans_lt (Nat.mul_lt_mul_of_pos_right (Nat.lt_size_self _) (Nat.two_pow_pos _))
  · rw [reduced_sum,high,← sum_add_distrib]
    apply sum_congr rfl
    intro p _
    unfold f
    split <;> simp only [add_zero,zero_add]

def threshold (k r B : ℕ) := (2*k*(k+1)+slope k r*r-slope k r*(B+1))/4

theorem small_waste {L : List ℕ} {k r B : ℕ} (u : ∀ x ∈ L, 2 ≤ x)
    (a : L.length = k) (s : L.sum = 2*k+r)
    (h : threshold k r B < energy L - k.choose 2) : waste L ≤ B := by
  by_contra! v
  have e := stability u a s
  have m : 4*(energy L-k.choose 2) + slope k r*(B+1) ≤ 2*k*(k+1)+slope k r*r := by
    have j : k.choose 2 ≤ energy L := by omega
    nlinarith only [e, Nat.mul_le_mul_left (slope k r) v, two_choose k,
      Nat.sub_add_cancel j]
  unfold threshold at h
  omega

theorem high_support {d k B : ℕ} {p : PermN (d+k)} (a : p ∈ Extremal.family d k)
    (v : k ≤ d)
    (h : threshold k (d-k) B < exponent (d := d) (k := k) p) :
    ∃ L : List ℕ, (∀ x ∈ L, 2 ≤ x) ∧ L.length = k ∧ L.sum = d+k ∧
      E p = energy L ∧ waste L ≤ B := by
  obtain ⟨L,u,t,s,e⟩ := full_list a
  rw [exponent,e] at h
  exact ⟨L,u,t,s,e,small_waste u t (by omega) h⟩

end
end GraphCounts.BitLayer.Excess
