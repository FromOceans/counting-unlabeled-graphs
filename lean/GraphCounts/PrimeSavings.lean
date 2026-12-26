import GraphCounts.PrimeCompact

/-! A single full-size table. All further tables are supported on deepBins. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset

def compactBound (n X : ℕ) :=
  (n+2)^(n/(X+1)) *
    (n+1)^((bins X).card + (deepBins X).card * (1+2*(n+4).size) + 5)

theorem compact_limit (n X : ℕ) : StageLimit n (compactBound n X) := by
  intro t P Q S e s a
  have z := schedule_of (compact X n (boundary t))
    (fun u v => compact_sound u v) S e s a
  rw [compact_card] at z
  apply (state_card n S _).trans
  apply (Nat.mul_le_mul_left _ z).trans
  have l : (boundary t).tail.length + 1 ≤ (n+4).size := by
    have := boundary_size e
    rw [List.length_tail]
    omega
  have h := Nat.pow_le_pow_right (show 0 < n+1 by omega)
    (Nat.add_le_add_left (Nat.mul_le_mul_left (deepBins X).card
      (Nat.add_le_add_left (Nat.mul_le_mul_left 2 l) 1)) (bins X).card)
  apply (Nat.mul_le_mul_left (n+1) (Nat.mul_le_mul_right ((n+1)^4)
    (Nat.mul_le_mul_left ((n+2)^(n/(X+1))) h))).trans
  rw [compactBound,pow_add _ _ 5]
  exact le_of_eq (by ring)

theorem compact_cache (n m X : ℕ) :
    (evaluate n m).2.size ≤ (n+3)*compactBound n X + (n+1)^2 :=
  cache_size_of n m _ (compact_limit n X)

theorem compact_calls (n m X : ℕ) :
    calls n m ≤ 1 + ((n+3)*compactBound n X + (n+1)^2) * (n+1) :=
  (calls_size n m).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (compact_cache n m X)) _)

end GraphCounts.BitLayer.OnePass.Cut
