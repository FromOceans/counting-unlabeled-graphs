import GraphCounts.PrimeTuned

/-! A quantitative supply of primes in disjoint dyadic bands.
Only a central binomial coefficient is used. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset

theorem central_prime_power (n : ℕ) (h : 0 < n) :
    n.centralBinom ≤ (2*n)^(smallPrimes (2*n)).card := by
  let f := fun p => p^n.centralBinom.factorization p
  have e : ∏ p ∈ smallPrimes (2*n), f p = n.centralBinom := by
    unfold smallPrimes
    rw [prod_filter_of_ne]
    · exact n.prod_pow_factorization_centralBinom
    · intro p _ t
      by_contra r
      exact t (by simp [f,Nat.factorization_eq_zero_of_non_prime _ r])
  rw [← e,← prod_const]
  apply prod_le_prod'
  intro p _
  unfold f
  rw [Nat.centralBinom_eq_two_mul_choose]
  exact Nat.pow_factorization_choose_le (by omega)

theorem prime_supply (b : ℕ) (h : 3 ≤ b) :
    2^b ≤ 2*b*(smallPrimes (2^b)).card := by
  let n := 2^(b-1)
  have l : 4 ≤ n := Nat.pow_le_pow_right (n := 2) (by decide) (show 2 ≤ b-1 by omega)
  have e : 2^b = 2*n := by
    unfold n
    conv_lhs => rw [show b = b-1+1 by omega,pow_succ']
  have u : 2^n ≤ n.centralBinom := by
    have v := Nat.four_pow_lt_mul_centralBinom n l
    rw [show (4:ℕ) = 2*2 by decide,mul_pow] at v
    exact Nat.le_of_mul_le_mul_left (v.le.trans
      (Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le)) (by positivity)
  have t := u.trans (central_prime_power n (by omega))
  rw [← e,← pow_mul,Nat.pow_le_pow_iff_right (by decide : 1 < 2)] at t
  rw [mul_assoc]
  exact e.trans_le (Nat.mul_le_mul_left _ t)

def band (B L : ℕ) := smallPrimes (2^(B+L)) \ smallPrimes (2^B)

theorem band_size (B L : ℕ) (a : 3 ≤ B+L) (z : 4*(B+L) ≤ 2^L) :
    2^B ≤ (band B L).card := by
  have u : smallPrimes (2^B) ⊆ smallPrimes (2^(B+L)) := by
    intro p h
    obtain ⟨v,g⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨range_mono (Nat.succ_le_succ
      (Nat.pow_le_pow_right (by decide) (Nat.le_add_right B L))) v,g⟩
  have d : (smallPrimes (2^B)).card ≤ 2^B := by
    have t : smallPrimes (2^B) ⊆ Icc 1 (2^B) := by
      intro p h
      obtain ⟨v,g⟩ := mem_filter.mp h
      exact mem_Icc.mpr ⟨g.pos,Nat.le_of_lt_succ (mem_range.mp v)⟩
    exact (card_le_card t).trans_eq (by simp)
  have l := prime_supply (B+L) a
  have r : 2*2^B ≤ (smallPrimes (2^(B+L))).card := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < 2*(B+L))
    apply le_trans _ l
    rw [pow_add]
    exact le_trans (le_of_eq (by ring)) (Nat.mul_le_mul_left (2^B) z)
  have x := card_sdiff_add_card_eq_card u
  unfold band
  omega

theorem band_mem {B L p : ℕ} (h : p ∈ band B L) :
    Nat.Prime p ∧ 2^B < p ∧ p ≤ 2^(B+L) := by
  obtain ⟨u,v⟩ := mem_sdiff.mp h
  obtain ⟨a,t⟩ := mem_filter.mp u
  refine ⟨t,?_,Nat.le_of_lt_succ (mem_range.mp a)⟩
  by_contra! z
  exact v (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le z),t⟩)

theorem band_unique {B L p i j : ℕ} (a : p ∈ band (B+i*L) L)
    (b : p ∈ band (B+j*L) L) : i = j := by
  have e (i j : ℕ) (v : i < j) : 2^(B+i*L+L) ≤ 2^(B+j*L) := by
    have := Nat.mul_le_mul_right L v
    rw [Nat.succ_mul] at this
    exact Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨_,l,u⟩ := band_mem a
  obtain ⟨_,w,t⟩ := band_mem b
  exact le_antisymm (le_of_not_gt fun v => (not_le_of_gt l) (t.trans (e _ _ v)))
    (le_of_not_gt fun v => (not_le_of_gt w) (u.trans (e _ _ v)))

end GraphCounts.BitLayer.OnePass.Cut
