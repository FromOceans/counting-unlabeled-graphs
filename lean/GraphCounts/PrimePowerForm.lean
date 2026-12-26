import GraphCounts.PrimeMomentTrace

/-! In the power model one node per term governs all lengths except
one. There is no restriction beyond the local weight cutoff. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset Decode
open scoped Classical
noncomputable section


variable {n : ℕ} {f : Fin n → ℕ → ℕ → ℚ} {x : Fin n → ℚ}

def PowerForm (f : Fin n → ℕ → ℕ → ℚ) (x : Fin n → ℚ) :=
  ∀ j i k, 2 ≤ i → i ≤ n → k*i ≤ n → f j i k = f j i 0 * x j ^ (k*i)

theorem center_power (d : ℕ) (δ : ℚ) :
    PowerForm (centerFactor d δ) (fun j => δ*centerPoint d j) := by
  intro j i k a _ c
  simp [centerFactor,c,show i ≠ 1 by omega,mul_pow]

def twoProbe (i j : Fin n) (z : ℕ) :=
  oneCol i ++ List.replicate z 2 ++ oneRow j

theorem two_weight (i j : Fin n) (z : ℕ) :
    n = (twoProbe i j z).sum ↔ rowWeight i = rowWeight j + 2*z := by
  have w : rowWeight i ≤ n := by have := i.isLt; unfold rowWeight; split <;> omega
  have r : (oneRow j).sum = rowWeight j := by unfold oneRow rowWeight; split <;> simp
  simp only [twoProbe,oneCol,List.sum_append,List.sum_replicate_nat,mul_one,r]
  omega

theorem two_menu (v : 4 ≤ n) (i j : Fin n) (z : ℕ) : OnMenu n (twoProbe i j z) := by
  intro k h
  simp only [twoProbe,oneCol,List.mem_append,List.mem_replicate,oneRow] at h
  rcases h with (a|b)|c
  · omega
  · omega
  · split at c <;> simp at c
    omega

theorem two_ones (i j : Fin n) (z : ℕ) :
    (twoProbe i j z).count 1 = n-rowWeight i := by
  unfold twoProbe oneCol oneRow
  split
  · simp [List.count_replicate]
  next a => simp [List.count_replicate,a]

theorem two_bound (v : 4 ≤ n) (i j : Fin n) {z : ℕ} (a : z ≤ 1)
    (t : ℕ) (w : t ∈ Icc 1 n) : (twoProbe i j z).count t * t ≤ n := by
  obtain ⟨l,r⟩ := mem_Icc.mp w
  have y : (oneRow j).count t ≤ 1 := by
    unfold oneRow; split <;> simp [List.count_singleton]; split <;> omega
  by_cases h : t = 1
  · rw [h,two_ones,mul_one]; omega
  simp only [twoProbe,oneCol,List.count_append,List.count_replicate]
  by_cases e : t = 2
  · subst t; norm_num; omega
  · simpa [h,Ne.symm h,e,Ne.symm e] using
      (Nat.mul_le_mul_right t y).trans (by simpa using r)

theorem two_rest (v : 4 ≤ n) (i j : Fin n) (z : ℕ) :
    restWeight n (twoProbe i j z) = rowWeight j + 2*z := by
  have e := rest_split (by omega) (two_menu v i j z)
  rw [two_ones] at e
  have r : (oneRow j).sum = rowWeight j := by unfold oneRow rowWeight; split <;> simp
  simp only [twoProbe,oneCol,List.sum_append,List.sum_replicate_nat,mul_one,r] at e
  unfold twoProbe oneCol
  omega

end
end GraphCounts.BitLayer.OnePass.Cut
