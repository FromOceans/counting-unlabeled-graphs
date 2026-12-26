import GraphCounts.PrimeUniform

/-! An explicit integer choice valid for every n.
For large d this saves (1+o(1)) sqrt(d log₂(d)/2) bits
in the base-two logarithm of the exponent. -/
namespace GraphCounts.BitLayer.OnePass.Cut

def tune (d : ℕ) := d.size/2 - 5*d.size.size

def gain (d q : ℕ) :=
  min d ((q*d).sqrt - (1+q*(7+2*headroom d q)))

def bestGain (d : ℕ) := max (d.sqrt/3) (gain d (tune d))

theorem gain_bound (n m d q : ℕ) (h : n ≤ 2^(2*d)) :
    (evaluate n m).2.size ≤ limit d (gain d q) ∧ calls n m ≤ limit d (gain d q) := by
  by_cases t : gain d q = 0
  · rw [t]
    exact subexp n m d 0 h (by simp)
  have a : 0 < q := by
    by_contra! u
    have v : q = 0 := by omega
    exact t (by simp [gain,v])
  apply uniform_bound n m d (gain d q) q h (min_le_left _ _) a
  unfold gain at *
  omega

theorem tuned_bound (n m : ℕ) :
    (evaluate n m).2.size ≤ limit (halfBits n) (bestGain (halfBits n)) ∧
      calls n m ≤ limit (halfBits n) (bestGain (halfBits n)) := by
  have h : n ≤ 2^(2*halfBits n) := (Nat.lt_size_self n).le.trans
    (Nat.pow_le_pow_right (by decide) (by unfold halfBits; omega))
  unfold bestGain
  rcases le_total ((halfBits n).sqrt/3) (gain (halfBits n) (tune (halfBits n))) with a|a
  · rw [max_eq_right a]
    exact gain_bound n m _ _ h
  · rw [max_eq_left a]
    exact automatic_bound n m

end GraphCounts.BitLayer.OnePass.Cut
