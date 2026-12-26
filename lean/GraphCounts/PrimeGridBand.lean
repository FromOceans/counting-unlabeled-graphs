import GraphCounts.PrimeAnyOrder
import GraphCounts.PrimeDensity

/-! A quantitative dyadic prime count with only a linear loss in
the bit length. The central binomial estimate also used by the
hardness reduction supplies all prime intervals needed here. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset Decode

def dyadicPrimes (t : ℕ) := primeBand (2^(2*t)+1) (2*2^(2*t)+1)

theorem dyadic_mem {p t : ℕ} (h : p ∈ dyadicPrimes t) :
    2^(2*t) < p ∧ p ≤ 2^(2*t+1) ∧ p.Prime := by
  obtain ⟨u,v,g⟩ := mem_band.mp h
  rw [pow_succ']
  exact ⟨u,Nat.le_of_lt_succ v,g⟩

theorem dyadic_disjoint {p t u : ℕ} (h : p ∈ dyadicPrimes t) (g : p ∈ dyadicPrimes u) :
    t = u := by
  obtain ⟨a,b,_⟩ := dyadic_mem h
  obtain ⟨x,y,_⟩ := dyadic_mem g
  have l := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (a.trans_le y)
  have r := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (x.trans_le b)
  omega

theorem dyadic_count (t : ℕ) (l : 8 ≤ t) :
    2^(2*t) ≤ 8*(2*t+1)*(dyadicPrimes t).card := by
  have ht : 8*(2*t+1) ≤ 2^t := by
    induction t, l using Nat.le_induction with
    | base => decide
    | succ t u ih => rw [pow_succ]; omega
  let n := 2^(2*t)
  let r := (dyadicPrimes t).card
  have hn : n = 2^t * 2^t := by unfold n; rw [two_mul,pow_add]
  have ha : 8 ≤ 2^t := by omega
  have hn' : 4 ≤ n := by nlinarith
  have hs : Nat.sqrt (2*n) ≤ 2*2^t := by
    have h := Nat.sqrt_le (2*n)
    nlinarith
  change n ≤ 8*(2*t+1)*r
  by_contra! z
  have h2 : 2*n = 2^(2*t+1) := by rw [pow_succ,mul_comm]
  have e : 2*t + (2*t+1)*Nat.sqrt (2*n) + 2*(2*n/3) + (2*t+1)*r ≤ 2*n := by
    have h := Nat.mul_le_mul_right (2^t) ht
    have g := Nat.mul_le_mul_left (2*t+1) hs
    nlinarith [Nat.div_mul_le_self (2*n) 3]
  apply (lt_irrefl r)
  apply band_density (t := r) hn'
  calc
    _ = 2^(2*t) * ((2^(2*t+1))^Nat.sqrt (2*n) * (2^2)^(2*n/3) * (2^(2*t+1))^r) := by
      rw [← h2]; rfl
    _ ≤ _ := by
      rw [show (4 : ℕ) = 2^2 by decide]
      simp only [← pow_mul,← pow_add]
      apply Nat.pow_le_pow_right (by decide)
      omega

end GraphCounts.BitLayer.OnePass.Cut
