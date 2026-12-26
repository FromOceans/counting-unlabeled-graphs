import GraphCounts.PrimePacking

/-! Compute the exponent of the lower certificate from the input bit length.
No primes, partitions or graphs are enumerated by the parameter search. -/
namespace GraphCounts.BitLayer.OnePass.Cut

def overheadBits (k m : ℕ) := 2*(k*m+1).size+2*k*(2*k).size
def supplyBits (k m B L : ℕ) := 2*k*((m+1).size-1)+floorBits k m B L
def weightBits (k m B L : ℕ) := B+m*L+L+2+ceilingBits k m B L

def certifyLower (D k m B L : ℕ) : Option ℕ :=
  let a := min (supplyBits k m B L - overheadBits k m) (D-weightBits k m B L)
  if 0 < k ∧ 3 ≤ B+L ∧ 4*(B+m*L+L) ≤ 2^L ∧
      overheadBits k m + a ≤ supplyBits k m B L ∧ weightBits k m B L + a ≤ D
  then some a else none

def planLower (D : ℕ) : Option ℕ :=
  let d := D/2
  let s := d.size
  let k := (d/(2*s)).sqrt
  let m := d.sqrt/(s*s)
  let L := (s+1)/2+s.size+4
  let B := (d-k*(m+2)*L)/(2*k)
  certifyLower D k m B L

theorem certify_lower_ok {D k m B L a n : ℕ} (h : certifyLower D k m B L = some a)
    (v : 2^D ≤ n) (modulus : ℕ) :
    2^(2^a) ≤ (evaluate n modulus).2.size ∧ 2^(2^a) < calls n modulus := by
  unfold certifyLower at h
  dsimp only at h
  split at h
  · next e =>
      obtain ⟨l,z,y,s,w⟩ := e
      have eq := Option.some.inj h
      rw [eq] at s w
      apply family_lower n modulus k m B L a l z y (sufficient_parts s)
      apply le_trans _ v
      apply Nat.pow_le_pow_right (by decide)
      unfold weightBits at w
      omega
  · contradiction

theorem plan_lower_ok {D a n : ℕ} (h : planLower D = some a)
    (v : 2^D ≤ n) (modulus : ℕ) :
    2^(2^a) ≤ (evaluate n modulus).2.size ∧ 2^(2^a) < calls n modulus :=
  certify_lower_ok h v modulus

theorem two_sided {D a n : ℕ} (h : planLower D = some a) (v : 2^D ≤ n) (m : ℕ) :
    2^(2^a) ≤ (evaluate n m).2.size ∧
    (evaluate n m).2.size ≤ limit (halfBits n) (bestGain (halfBits n)) ∧
    2^(2^a) < calls n m ∧ calls n m ≤ limit (halfBits n) (bestGain (halfBits n)) := by
  obtain ⟨x,y⟩ := plan_lower_ok h v m
  obtain ⟨z,w⟩ := tuned_bound n m
  exact ⟨x,z,y,w⟩

end GraphCounts.BitLayer.OnePass.Cut
