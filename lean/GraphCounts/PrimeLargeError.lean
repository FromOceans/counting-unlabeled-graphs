import GraphCounts.PrimeRobust

/-! Multiplying actual lower endpoints saves the prime-density
loss on all residual axes in the bound on the admissible error. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset Decode
open scoped Classical
noncomputable section

variable {k B a n r : ℕ}

def residualBits (k B : ℕ) := gridBits k B - (axisBits k B+k+3)

theorem residual_floor (i : Fin k) {x : Vertex k} (v : x ∈ vertices (dyadicAxes k B)) :
    2^(gridBits k B-(axisBits k B+k)) ≤ (residualProd i x).totient := by
  let f := fun j : Fin k => 2*(B+j.val)
  have h (j : Fin k) : 2^f j ≤ x j - 1 := by
    have a : 2^f j < x j := (dyadic_mem (Fintype.mem_piFinset.mp v j)).1
    omega
  have z := prime_product_floor (fun j => 2^f j) (dyadic_box k B) x v h (univ.erase i)
  rw [prod_pow_eq_pow_sum] at z
  apply le_trans _ z
  apply Nat.pow_le_pow_right (by decide)
  have t : (∑ j, (f j+1)) = gridBits k B := grid_exact k B
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one,
    ← add_sum_erase _ f (mem_univ i)] at t
  have u : f i ≤ axisBits k B := by unfold f axisBits; omega
  omega

theorem residual_margin (l : 8 ≤ B) (u : gridLoss k B + a ≤ gridBits k B) :
    WideResidual (dyadicAxes k B) (2^a) (2^residualBits k B) := by
  intro i x hx
  by_cases p : residualBits k B ≤ a
  · have s := dyadic_separation (dyadic_enough l u) i x hx
    have y := Nat.pow_le_pow_right (by decide : 0 < 2) p
    omega
  have q := Nat.pow_le_pow_right (by decide : 0 < 2) (le_of_not_ge p)
  have y : gridBits k B-(axisBits k B+k) = residualBits k B+3 := by
    unfold residualBits at *
    omega
  apply le_trans _ (residual_floor i hx)
  rw [y,pow_add]
  norm_num
  have z : 0 < 2^a := by positivity
  omega

theorem large_error_grid {w : ℕ} {t : Contraction w} {out : Wire w →ₗ[ℚ] ℚ}
    (l : 8 ≤ B) (c : 0 < k) (size : 5*2^r ≤ 2^a)
    (u : gridLoss k B + a ≤ gridBits k B) (v : 2^(1+a+gridBits k B) ≤ n)
    (all : ∀ x, 0 < x → x ≤ n → x ∈ leaves t)
    (nd : (leaves t).Nodup)
    (rep : ApproxPartitions (2^(residualBits k B+r)) n t out) :
    2^(2^r) ≤ (n+1)*w := by
  rw [pow_add] at rep
  exact adaptive_dyadic (Or.inr ⟨rfl,size⟩) (residual_margin l u) l c u v all nd rep

end
end GraphCounts.BitLayer.OnePass.Cut
