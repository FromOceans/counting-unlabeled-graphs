import GraphCounts.PrimeProjection

/-! Rational dual witnesses for powers of two dividing the reduced coefficients.
D is a common denominator. All checks use natural numbers. -/
namespace GraphCounts.BitLayer.Extremal
open Finset Decode

structure Dual (d : ℕ) where
  D : ℕ
  lam : ℕ
  mu : ℕ
  w : ℕ → ℕ
  pos : 0 < D
  valid : ∀ p ∈ primes d, lam ≤ (p-1)*(w p + mu)

namespace Dual
variable {d : ℕ} (c : Dual d)

def cost := ∑ p ∈ primes d, (p-1)*c.w p^2

theorem mass {L : List ℕ} (u : ∀ x ∈ L, 2 ≤ x ∧ x ≤ d+1) :
    c.lam*L.length + c.mu*L.length ≤
      (∑ p ∈ primes d, (p-1)*c.w p * freq L p) + c.mu*L.sum := by
  rw [aggregate u (fun p => (p-1)*c.w p)]
  induction L with
  | nil => simp
  | cons x L ih =>
    obtain ⟨⟨hx,b⟩,ht⟩ := List.forall_mem_cons.mp u
    have v := Nat.minFac_le (show 0 < x by omega)
    have t : x.minFac ∈ primes d := mem_filter.mpr
      ⟨mem_range.mpr (by omega), Nat.minFac_prime (by omega)⟩
    rw [List.length_cons,List.map_cons,List.sum_cons,List.sum_cons]
    nlinarith only [ih ht,c.valid _ t,
      Nat.mul_le_mul_left c.mu (show x.minFac-1+1 ≤ x by omega)]

theorem squares (L : List ℕ) :
    2*c.D*(∑ p ∈ primes d, (p-1)*c.w p * freq L p) ≤
      c.D^2*diagonal d L + c.cost := by
  unfold cost diagonal
  rw [Finset.mul_sum,Finset.mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro p _
  have sq (x y : ℕ) : 2*x*y ≤ x^2+y^2 := by
    rcases le_total x y with e|e
    · obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le e
      nlinarith
    · obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le e
      nlinarith
  nlinarith only [Nat.mul_le_mul_left (p-1) (sq (c.D*freq L p) (c.w p))]

theorem bound {L : List ℕ} (h : ∀ x ∈ L, 2 ≤ x) (s : L.sum = d+L.length) :
    2*c.D*c.lam*L.length ≤ c.D^2*diagonal d L + c.cost + 2*c.D*c.mu*d := by
  have a := c.mass (cycle_bounds h s)
  rw [s] at a
  nlinarith only [Nat.mul_le_mul_left (2*c.D) a, c.squares L]

def certifies (k z : ℕ) : Prop :=
  2*c.D^2*z + c.cost + 2*c.D*c.mu*d <
    2*c.D*c.lam*k + c.D^2*(2*k-d) + 2*c.D^2

theorem floor_bound {L : List ℕ} {z : ℕ} (h : ∀ x ∈ L, 2 ≤ x)
    (s : L.sum = d+L.length) (v : c.certifies L.length z) :
    z + L.length.choose 2 ≤ energy L := by
  unfold certifies at v
  by_contra! t
  have i : energy L + 1 ≤ z + L.length.choose 2 := t
  nlinarith only [c.bound h s, v, Nat.mul_le_mul_left (c.D^2) (reduced_lower h s),
    Nat.mul_le_mul_left (2*c.D^2) i]

theorem divides {k z : ℕ} (v : c.certifies k z) :
    2^z ∣ Short.reduced d (d+k) := by
  apply Nat.dvd_of_mul_dvd_mul_left (Nat.two_pow_pos (skip d))
  rw [← pow_add,Short.factor]
  apply dvd_sum
  intro p hp
  have a := (mem_filter.mp (mem_filter.mp hp).1).2
  obtain ⟨L,s,h,m,t⟩ := Taper.full_cycles p (mem_filter.mp hp).2
  rw [a] at m
  have b : L.length = k := by omega
  have w := c.floor_bound h (by omega) (show c.certifies L.length z by rwa [b])
  rw [b] at w
  rw [normWeight,t,a]
  apply Nat.pow_dvd_pow
  have e : skip d + (d+k).choose 2 = (d+k)*d + k.choose 2 := by
    unfold skip
    nlinarith only [two_choose (d+1),two_choose (d+k),two_choose k]
  omega

end Dual
end GraphCounts.BitLayer.Extremal
