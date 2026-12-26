import GraphCounts.PrimeProfile

/-! A smooth partition count replaces the largest histogram in the
executable upper bound. The cutoff X only affects the error factor. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset

def overhead (n X : ℕ) :=
  (n+2)^(n/(X+1)) * (n+1)^((deepBins X).card * (1+2*(n+4).size) + 5)

theorem profile_limit (n X : ℕ) : StageLimit n (peak n * overhead n X) := by
  intro t P Q S e s a
  have z := schedule_of (profile X n (boundary t))
    (fun u v => profile_sound u v) S e s a
  rw [profile_card] at z
  apply (state_card n S _).trans
  apply (Nat.mul_le_mul_left _ z).trans
  have l : (boundary t).tail.length + 1 ≤ (n+4).size := by
    have := boundary_size e
    rw [List.length_tail]
    omega
  have h := Nat.pow_le_pow_right (show 0 < n+1 by omega)
    (Nat.mul_le_mul_left (deepBins X).card (Nat.add_le_add_left (Nat.mul_le_mul_left 2 l) 1))
  apply (Nat.mul_le_mul_left (n+1) (Nat.mul_le_mul_right ((n+1)^4)
    (Nat.mul_le_mul_left ((n+2)^(n/(X+1))) (Nat.mul_le_mul (level_bound e) h)))).trans
  rw [overhead,pow_add _ _ 5]
  exact le_of_eq (by ring)

theorem cache_upper (n m X : ℕ) :
    (evaluate n m).2.size ≤ (n+3)*(peak n * overhead n X) + (n+1)^2 :=
  cache_size_of n m _ (profile_limit n X)

theorem calls_upper (n m X : ℕ) :
    calls n m ≤ 1 + ((n+3)*(peak n * overhead n X) + (n+1)^2) * (n+1) :=
  (calls_size n m).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (cache_upper n m X)) _)

theorem cache_bounds (n m X : ℕ) {p : ℕ} (g : Nat.Prime p) (v : 5 ≤ p) :
    (smoothBags n p (p+1)).card ≤ (evaluate n m).2.size ∧
      (evaluate n m).2.size ≤ (n+3)*(peak n * overhead n X) + (n+1)^2 :=
  ⟨cache_lower n m g v,cache_upper n m X⟩

end GraphCounts.BitLayer.OnePass.Cut
