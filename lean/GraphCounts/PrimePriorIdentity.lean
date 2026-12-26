import GraphCounts.PrimePriorRow

/-! Factor identities cancel all unchanged coordinates without ever
dividing by an individual local factor. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset Decode
open scoped Classical
noncomputable section


open Real

variable {n s : ℕ} {f : Fin s → ℕ → ℕ → ℚ} {ε : ℚ} {w : ℕ → ℕ → ℝ}

def weightedTerm (f : Fin s → ℕ → ℕ → ℚ) (w : ℕ → ℕ → ℝ)
    (j : Fin s) (i y : ℕ) := w i y * (f j i y : ℝ)

theorem neighbor_cross (f : Fin s → ℕ → ℕ → ℚ) (p : Nat.Partition n) (j : Fin s)
    {i : ℕ} (l : i ∈ Icc 1 n) (y : ℕ) :
    localProd f (Icc 1 n) (neighborAt p.parts.toList i y) j * f j i (p.parts.toList.count i) =
    termAt f p j * f j i y := by
  let L := p.parts.toList
  have g : (∏ k ∈ (Icc 1 n).erase i, f j k ((neighborAt L i y).count k)) =
      ∏ k ∈ (Icc 1 n).erase i, f j k (L.count k) := by
    apply prod_congr rfl
    intro k w
    rw [neighborAt,exchange_count,if_neg (mem_erase.mp w).1]
  unfold termAt localProd
  rw [← prod_erase_mul _ _ l,← prod_erase_mul (Icc 1 n) (fun k => f j k (L.count k)) l,g]
  simp only [neighborAt,exchange_count,if_true,List.count_replicate_self]
  unfold L
  ring

theorem row_identity (f : Fin s → ℕ → ℕ → ℚ) (p : Nat.Partition n) (j : Fin s)
    {i : ℕ} (l : i ∈ Icc 1 n) {D : ℕ → ℝ} (g : ∀ y, 0 < w i y) (v : 0 < D i) :
    rowCost f w D p j i * (weightedTerm f w j i (p.parts.toList.count i) * D i) =
    (termAt f p j : ℝ) * (∑ y ∈ range (n/i+1), weightedTerm f w j i y) := by
  unfold rowCost weightedTerm
  rw [mul_right_comm (w i _),← mul_assoc,div_mul_cancel₀ _ (mul_pos (g _) v).ne',
    sum_mul,mul_sum]
  apply sum_congr rfl
  intro y _
  rw [mul_assoc,← Rat.cast_mul,neighbor_cross f p j l,Rat.cast_mul]
  ring

theorem weighted_nonneg (b : ∀ j i k, 0 ≤ f j i k) (j : Fin s) {i : ℕ}
    (g : ∀ y, 0 < w i y) (y : ℕ) : 0 ≤ weightedTerm f w j i y :=
  mul_nonneg (g y).le (by exact_mod_cast b j i y)

theorem weighted_pos (b : ∀ j i k, 0 ≤ f j i k) (p : Nat.Partition n) (j : Fin s)
    (g : ∀ i ∈ Icc 1 n, ∀ y, 0 < w i y) (z : 0 < (termAt f p j : ℝ)) :
    0 < priorTotal n (weightedTerm f w j) := by
  have nn : 0 < termAt f p j := by exact_mod_cast z
  apply prod_pos
  intro i l
  have u := menu_count_bound (parts_menu p) (by rw [Multiset.sum_toList,p.parts_sum]) l
  apply lt_of_lt_of_le _ (single_le_sum (f := weightedTerm f w j i)
    (fun _ _ => weighted_nonneg b j (g i l) _) u)
  apply mul_pos (g i l _)
  exact_mod_cast (lt_of_le_of_ne (b j i (p.parts.toList.count i))
    (fun y => nn.ne' (prod_eq_zero l y.symm)))

end
end GraphCounts.BitLayer.OnePass.Cut
