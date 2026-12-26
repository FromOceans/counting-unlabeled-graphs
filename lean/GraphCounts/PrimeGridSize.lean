import GraphCounts.PrimeGridBand

/-! Use disjoint prime intervals (4^t,2*4^t] for t from B to B+k-1.
The upper endpoint product is exactly 2^(2*k*B+k^2). -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset

def dyadicAxes (k B : ℕ) : Axes k := fun i => dyadicPrimes (B+i.val)
def gridBits (k B : ℕ) := 2*k*B + k*k
def axisBits (k B : ℕ) := 2*(B+k)
def densityBits (k B : ℕ) := (16 * axisBits k B).size

theorem grid_exact (k B : ℕ) :
    (∑ i : Fin k, (2*(B+i.val)+1)) = gridBits k B := by
  rw [Fin.sum_univ_eq_sum_range (fun i => 2*(B+i)+1)]
  unfold gridBits
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ,ih]
    ring

theorem dyadic_box (k B : ℕ) : PrimeBox (dyadicAxes k B) (2^gridBits k B) := by
  constructor
  · exact fun _ _ h => (dyadic_mem h).2.2
  · intro i j a hi hj
    have t := dyadic_disjoint hi hj
    exact Fin.ext (Nat.add_left_cancel t)
  · intro x hx
    rw [← grid_exact,← prod_pow_eq_pow_sum]
    exact prod_le_prod' fun i _ => (dyadic_mem (Fintype.mem_piFinset.mp hx i)).2.1

theorem dyadic_sum_bound (k B : ℕ) :
    axisSum (dyadicAxes k B) ≤ k * 2^axisBits k B := by
  have h (i : Fin k) : (dyadicAxes k B i).card ≤ 2^axisBits k B := by
    have a : dyadicAxes k B i ⊆ Icc 1 (2^axisBits k B) := by
      intro p hp
      obtain ⟨_,l,g⟩ := dyadic_mem hp
      exact mem_Icc.mpr ⟨g.pos,l.trans (Nat.pow_le_pow_right (by decide)
        (by unfold axisBits; omega))⟩
    simpa using card_le_card a
  simpa [axisSum] using sum_le_card_nsmul univ (fun i => (dyadicAxes k B i).card)
    (2^axisBits k B) (fun i _ => h i)

theorem dyadic_volume (k B : ℕ) (l : 8 ≤ B) :
    2^gridBits k B ≤ 2^(k*densityBits k B) * (vertices (dyadicAxes k B)).card := by
  have h (i : Fin k) : 2^(2*(B+i.val)+1) ≤
      2^densityBits k B * (dyadicAxes k B i).card := by
    rw [pow_succ']
    have s := Nat.mul_le_mul_left 2 (dyadic_count (B+i.val) (by omega))
    rw [← mul_assoc] at s
    apply s.trans
    apply Nat.mul_le_mul_right
    apply le_trans _ (Nat.lt_size_self _).le
    unfold axisBits
    omega
  have z := prod_le_prod' (s := univ) (fun i _ => h i)
  rw [prod_pow_eq_pow_sum,grid_exact,prod_mul_distrib,prod_const,card_univ,
    Fintype.card_fin,← pow_mul,Nat.mul_comm (densityBits k B)] at z
  rwa [vertices,Fintype.card_piFinset]

end GraphCounts.BitLayer.OnePass.Cut
