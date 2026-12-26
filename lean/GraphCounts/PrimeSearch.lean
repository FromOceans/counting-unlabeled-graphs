import GraphCounts.DualAlgorithm

/-! Try the Lagrange multipliers for each prefix of prime lengths.
The factorial clears all reciprocal denominators. Soundness holds
independently of which candidate is optimal. -/
namespace GraphCounts.BitLayer.Extremal
open Finset

def candidate (d k j : ℕ) : Dual d :=
  let P := primes j
  let m := P.card
  let R := d.factorial
  let S := ∑ p ∈ P, R / (p-1)
  let W := ∑ p ∈ P, (p-1)
  if k = d then makeDual d 1 (2*k) k
  else if m*k*R ≤ S*d then makeDual d (S*R) (k*R*R) 0
  else makeDual d ((W*S-m*m*R)*R) ((W*k-m*d)*R*R) ((m*k*R-S*d)*R)

def minExponent (d k : ℕ) :=
  (range (d+1)).sup (fun j => (candidate d k j).zeros k)

theorem lower_ok (d k : ℕ) : 2^minExponent d k ∣ Short.reduced d (d+k) := by
  obtain ⟨j,_,e⟩ := exists_mem_eq_sup (range (d+1)) ⟨0,mem_range.mpr (by omega)⟩
    (fun j => (candidate d k j).zeros k)
  rw [minExponent,e]
  exact Dual.zeros_ok _ _

end GraphCounts.BitLayer.Extremal
