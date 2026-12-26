import GraphCounts.PrimeDominance

/-! Multiplicative distortion by at most a factor of 2^e.
An exact zero forces a zero, until the weight mask is removed. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset Decode
open scoped Classical
noncomputable section


def Near (e : ℕ) (x y : ℚ) : Prop := x ≤ 2^e*y ∧ |y| ≤ 2^e*x

variable {ι : Type} [Fintype ι]

theorem distorted_rank {m e : ℕ} (A F : Matrix ι ι ℚ)
    (r s : ι → ℚ) (g : ι → ι → ℕ)
    (rp : ∀ i, 0 < r i) (sp : ∀ i, 0 < s i)
    (diag : ∀ i, F i i = r i * 2^g i i * s i)
    (ub : ∀ i j, F i j ≤ r i * 2^g i j * s j)
    (card : Fintype.card ι ≤ 2^m)
    (sep : ∀ i j, i ≠ j → 2*g i j + (2*m+4*e+1) ≤ g i i + g j j)
    (h : ∀ i j, Near e (F i j) (A i j)) :
    Fintype.card ι ≤ A.rank := by
  let w := fun i => r i * 2^(g i i / 2)
  have wp (i) : 0 < w i := mul_pos (rp i) (by positivity)
  have dp (j) : 0 < A j j := by
    have l := (h j j).1
    rw [diag] at l
    exact pos_of_mul_pos_right (lt_of_lt_of_le
      (mul_pos (mul_pos (rp j) (by positivity)) (sp j)) l) (by positivity)
  apply scaled_full_rank A w wp dp
  intro i j ne
  have num : (Fintype.card ι : ℚ) ≤ 2^m := by exact_mod_cast card
  have off := (h i j).2.trans (mul_le_mul_of_nonneg_left (ub i j) (by positivity))
  have bound : m+e+g i j+g j j/2+e ≤ g i i/2 + g j j := by
    have := sep i j ne
    omega
  have bot := (h j j).1
  rw [diag] at bot
  apply le_of_mul_le_mul_right _ (show (0 : ℚ) < 2^e by positivity)
  calc
    _ ≤ 2^m * (2^e * (r i * 2^g i j * s j)) * w j * 2^e :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul num off (abs_nonneg _) (by positivity)) (wp j).le) (by positivity)
    _ = (r i * r j * s j) * 2^(m+e+g i j+g j j/2+e) := by
      simp only [pow_add,w]; ring
    _ ≤ (r i * r j * s j) * 2^(g i i/2 + g j j) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) bound)
        (mul_pos (mul_pos (rp i) (rp j)) (sp j)).le
    _ = w i * (r j * 2^g j j * s j) := by rw [pow_add]; unfold w; ring
    _ ≤ w i * (2^e * A j j) := mul_le_mul_of_nonneg_left bot (wp i).le
    _ = _ := by ring

end
end GraphCounts.BitLayer.OnePass.Cut
