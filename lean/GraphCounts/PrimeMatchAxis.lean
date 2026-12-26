import GraphCounts.PrimeMatchFiber

/-! The missing prime in the residual totient is paid for by using
extra copies of the shorter length. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset Decode
open scoped Classical
noncomputable section

variable {P J : List ℕ} {B k n w e q r m : ℕ}

def axisFloor {k : ℕ} (B : ℕ) (i : Fin k) :=
  ∏ j ∈ univ.erase i, 2^(2*(B+j.val))

theorem floor_full (B : ℕ) (i : Fin k) :
    2^(2*(B+i.val))*axisFloor B i = 2^(gridBits k B-k) := by
  unfold axisFloor
  rw [mul_prod_erase _ (fun j : Fin k => 2^(2*(B+j.val))) (mem_univ i),prod_pow_eq_pow_sum]
  have t := grid_exact k B
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at t
  congr 1
  omega

theorem axis_good (i : Fin k) (l : 8 ≤ B) {x : Vertex k} (v : x ∈ vertices (dyadicAxes k B)) :
    Nat.Coprime 2 (residualProd i x) ∧ axisFloor B i ≤ (residualProd i x).totient := by
  have h (j : Fin k) : 2^(2*(B+j.val)) < x j :=
    (dyadic_mem (Fintype.mem_piFinset.mp v j)).1
  constructor
  · apply Nat.Coprime.prod_right
    intro j _
    have a := (dyadic_mem (Fintype.mem_piFinset.mp v j)).2.2
    have b := (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show 1 ≤ 2*(B+j.val) by omega)).trans_lt (h j)
    exact (Nat.coprime_primes Nat.prime_two a).mpr (by simpa using b.ne)
  · exact prime_product_floor (fun j : Fin k => 2^(2*(B+j.val))) (dyadic_box k B) x v
      (fun j => by dsimp only; have := h j; omega) (univ.erase i)

theorem match_axis (l : 8 ≤ B) (x : Slice e n P J w) (dis : P.Disjoint J)
    (all : ∀ i, 0 < i → i ≤ 2^gridBits k B → i ∈ P ++ J)
    (cost : 2*q*(m*2^gridBits k B) ≤ n) (size : 5*r ≤ m)
    (gap : 2*r+4*e+1 ≤ q^2 * 2^(gridBits k B-k)*(r+1))
    (small : w*(m*2^gridBits k B+1) < 2^r) (i : Fin k) :
    FiberLimit (dyadicAxes k B) (2^gridBits k B) (2*m) P J i := by
  intro a b T ha hb u v _ p f
  have h : GoodLetters T (2^gridBits k B) (axisFloor B i) := by
    intro t ht
    have z := p t ht
    obtain ⟨y,s,rfl⟩ := f t ht
    exact ⟨z.1,(Nat.le_mul_of_pos_left _ u).trans z.2.2.2.2.2.1,axis_good i l s⟩
  apply match_fiber x (all 1 Nat.one_pos (Nat.pow_pos (by decide))) dis h
    (fun j hj => all j (h j hj).1 (h j hj).2.1) u v p cost size _ small
  have t : 2^(2*(B+i.val)) ≤ min a b :=
    le_min (dyadic_mem ha).1.le (dyadic_mem hb).1.le
  apply gap.trans
  rw [← floor_full B i]
  apply le_trans _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left (q^2) t))
  exact le_of_eq (by ring)

end
end GraphCounts.BitLayer.OnePass.Cut
