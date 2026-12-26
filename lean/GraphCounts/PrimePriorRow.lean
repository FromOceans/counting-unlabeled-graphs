import GraphCounts.PrimePriorMass

/-! Row sums of the reweighted neighbor tests. The unchanged value
is kept exact in the comparison. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset Decode
open scoped Classical
noncomputable section


open Real

variable {n s : ℕ} {f : Fin s → ℕ → ℕ → ℚ} {ε : ℚ} {w : ℕ → ℕ → ℝ}

def rowCost (f : Fin s → ℕ → ℕ → ℚ) (w : ℕ → ℕ → ℝ) (D : ℕ → ℝ)
    (p : Nat.Partition n) (j : Fin s) (i : ℕ) :=
  (∑ y ∈ range (n/i+1), w i y *
    (localProd f (Icc 1 n) (neighborAt p.parts.toList i y) j : ℝ)) /
  (w i (p.parts.toList.count i) * D i)

theorem unchanged (f : Fin s → ℕ → ℕ → ℚ) (p : Nat.Partition n) (j : Fin s) (i : ℕ) :
    localProd f (Icc 1 n) (neighborAt p.parts.toList i (p.parts.toList.count i)) j =
      termAt f p j := by
  unfold termAt localProd
  apply prod_congr rfl
  intro k _
  by_cases e : k = i
  · subst k; simp [neighborAt,exchange_count]
  · simp [neighborAt,exchange_count,e]

theorem row_budget {i : ℕ} {D : ℕ → ℝ} (p : Nat.Partition n)
    (h : TestsWithin n ε f) (a : 0 ≤ ε) (l : ε < 1)
    (q : i ∈ Icc 1 n) (g : ∀ y, 0 < w i y) (v : 0 < D i)
    (t : ((ε:ℝ)/(1-ε)) * (∑ y ∈ alternatives n i p.parts.toList, w i y) ≤
      (D i - 1) * w i (p.parts.toList.count i)) :
    ∑ j, rowCost f w D p j i ≤ ∑ j, (termAt f p j : ℝ) := by
  let A := ∑ j, (termAt f p j : ℝ)
  have r : 1-(ε:ℝ) ≤ A := by unfold A; exact_mod_cast valid_total h p
  have k : 0 < 1-(ε:ℝ) := by exact_mod_cast (show 0 < 1-ε by linarith)
  have z : 0 ≤ (ε:ℝ) := by exact_mod_cast a
  have b : p.parts.toList.sum = n := by rw [Multiset.sum_toList,p.parts_sum]
  have x := menu_count_bound (parts_menu p) b q
  let F := fun y j => w i y * (localProd f (Icc 1 n) (neighborAt p.parts.toList i y) j : ℝ)
  have c : (∑ y ∈ alternatives n i p.parts.toList, ∑ j, F y j) ≤
      (D i - 1) * w i (p.parts.toList.count i) * A := by
    have y : (ε:ℝ) ≤ ((ε:ℝ)/(1-ε))*A := by
      apply le_trans _ (mul_le_mul_of_nonneg_left r (div_nonneg z k.le))
      rw [div_mul_cancel₀ _ k.ne']
    apply le_trans _ (mul_le_mul_of_nonneg_right t (k.le.trans r))
    rw [mul_right_comm,mul_sum]
    apply sum_le_sum
    intro m w0
    unfold F
    rw [← mul_sum,← Rat.cast_sum,mul_comm _ (w i m)]
    apply mul_le_mul_of_nonneg_left _ (g m).le
    apply le_trans _ y
    change (productValue f n (neighborAt p.parts.toList i m) : ℝ) ≤ _
    exact_mod_cast neighbor_value h (parts_menu p) b q w0
  unfold rowCost
  simp only [div_eq_mul_inv]
  rw [← sum_mul,← div_eq_mul_inv,div_le_iff₀ (mul_pos (g _) v),sum_comm,
    ← sum_erase_add _ _ x]
  simp only [unchanged]
  rw [← mul_sum]
  unfold alternatives at c
  unfold F A at c
  linarith only [c]

end
end GraphCounts.BitLayer.OnePass.Cut
