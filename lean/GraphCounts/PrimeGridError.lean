import GraphCounts.PrimeGridPlan

/-! Bound the loss of the finite grid certificate to within O(k)
bits of the double logarithm. No asymptotic estimates for primes. -/
namespace GraphCounts.BitLayer.OnePass.Cut

theorem grid_threshold {D : ℕ} (h : 32 ≤ D.size) :
    32 ≤ gridScale D ∧ gridScale D ≤ gridDim D := by
  have a (s : ℕ) (l : 32 ≤ s) : 2*(2*s)^3 ≤ 2^s := by
    induction s, l using Nat.le_induction with
    | base => decide
    | succ s u ih =>
      rw [pow_succ 2 s]
      nlinarith [Nat.mul_le_mul_left (s*s) u,Nat.mul_le_mul_left s u]
  have v : gridScale D ≤ 2*D.size := by
    have e : D.size.size ≤ D.size := Nat.size_le.mpr Nat.lt_two_pow_self
    unfold gridScale
    omega
  have l : 32 ≤ gridScale D := by unfold gridScale; omega
  have t : (gridScale D)^3 ≤ D := by
    have z : 2^D.size ≤ 2*D := by
      have p := Nat.lt_size.mp (show D.size-1 < D.size by omega)
      conv_lhs => rw [show D.size = D.size-1+1 by omega,pow_succ']
      exact Nat.mul_le_mul_left _ p
    have r := Nat.pow_le_pow_left v 3
    have y := a _ h
    omega
  refine ⟨l,Nat.le_sqrt'.mpr ((Nat.le_div_iff_mul_le (by omega)).mpr ?_)⟩
  rwa [← pow_succ]

theorem density_loss {D k B t : ℕ} (e : t = gridScale D) (p : 8 ≤ t)
    (u : k^2*t ≤ D) (v : 2*axisBits k B ≤ k*t+8*k) :
    2*densityBits k B ≤ t+10 := by
  have a : axisBits k B ≤ k*t := by have := Nat.mul_le_mul_left k p; omega
  have b : t < 2^(D.size.size+1) := by
    rw [pow_succ']
    have := Nat.lt_size_self D.size
    have := (Nat.size_le.mpr Nat.lt_two_pow_self : D.size.size ≤ D.size)
    unfold gridScale at e
    omega
  have w : (16*axisBits k B)^2 < 2^(t+9) := by
    apply lt_of_le_of_lt (Nat.pow_le_pow_left (Nat.mul_le_mul_left 16 a) 2)
    calc
      _ = 2^8 * ((k^2*t)*t) := by ring
      _ ≤ 2^8 * (D*t) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ u)
      _ < 2^8 * (2^D.size*2^(D.size.size+1)) :=
        Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt (Nat.lt_size_self _) b)
          (by decide)
      _ = 2^(t+9) := by rw [← pow_add,← pow_add]; congr 1; unfold gridScale at e; omega
  by_contra! r
  have z := Nat.lt_size.mp (show densityBits k B-1 < (16*axisBits k B).size by
    unfold densityBits at *; omega)
  have s := (Nat.pow_le_pow_left z 2).trans_lt w
  rw [← pow_mul,Nat.pow_lt_pow_iff_right (by decide : 1 < 2)] at s
  omega

theorem grid_loss_bound {D k B t : ℕ} (e : t = gridScale D) (p : 8 ≤ t)
    (u : k^2*t ≤ D) (v : 2*axisBits k B ≤ k*t+8*k) :
    gridLoss k B ≤ k*t+18*k := by
  have x := Nat.mul_le_mul_left k (density_loss e p u v)
  have y := (Nat.size_le.mpr Nat.lt_two_pow_self : (9*k).size ≤ 9*k)
  unfold gridLoss
  nlinarith only [x,y,v]

end GraphCounts.BitLayer.OnePass.Cut
