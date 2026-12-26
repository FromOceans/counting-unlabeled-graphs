import GraphCounts.PrimeFlipAverage

/-! The average flip estimate gives a point mass lower bound
under the product distribution of the chosen term. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset Decode
open scoped Classical
noncomputable section


variable {n s : ℕ} {f : Fin s → ℕ → ℕ → ℚ} {ε : ℚ} {D T : Finset ℕ} {L : List ℕ}

theorem flip_reweight (f : Fin s → ℕ → ℕ → ℚ) (j : Fin s)
    (L : List ℕ) {i : ℕ} (u : i ∈ Icc 1 n) :
    localProd f (Icc 1 n) (flipList i L) j * f j i (L.count i) =
      localProd f (Icc 1 n) L j * f j i (1-L.count i) := by
  have g : (∏ k ∈ (Icc 1 n).erase i, f j k ((flipList i L).count k)) =
      ∏ k ∈ (Icc 1 n).erase i, f j k (L.count k) := by
    apply prod_congr rfl
    intro k w
    rw [flipList,exchange_count,if_neg (mem_erase.mp w).1]
  unfold localProd
  rw [← prod_erase_mul _ _ u,← prod_erase_mul (Icc 1 n) (fun k => f j k (L.count k)) u,g]
  simp only [flipList,exchange_count,if_true,List.count_replicate_self]
  ring

def cubeTotal (f : Fin s → ℕ → ℕ → ℚ) (D : Finset ℕ) (j : Fin s) :=
  ∏ i ∈ D, (f j i 1 + f j i 0)

theorem flip_mass (h : TestsWithin n ε f) (a : 0 ≤ ε) (p : ε < 1)
    (v : ∀ j i k, 0 ≤ f j i k) (b : D ⊆ Icc 1 n)
    (u : OnMenu n L) (x : L.sum = n) (e : ∀ i ∈ D, L.count i ≤ 1) :
    ∃ j, 0 < cubeTotal f D j ∧
      (1-ε)^D.card * cubeTotal f D j ≤ localProd f D L j := by
  obtain ⟨j,y,t⟩ := flip_choice h a p v b u x
  let A := localProd f (Icc 1 n) L j
  let B := fun i => localProd f (Icc 1 n) (flipList i L) j
  change 0 < A at y
  change (1-ε)*(∑ i ∈ D, B i) ≤ D.card*ε*A at t
  let q := fun i => (1-ε)*(A+B i)/A
  have m : ∑ i ∈ D, q i ≤ (D.card:ℚ) := by
    unfold q
    simp only [div_eq_mul_inv]
    rw [← sum_mul,← div_eq_mul_inv,← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,div_le_iff₀ y]
    linarith
  have qn (i) (_ : i ∈ D) : 0 ≤ q i := by
    have t : 0 ≤ B i := prod_nonneg (fun _ _ => v _ _ _)
    exact div_nonneg (mul_nonneg (by linarith) (by linarith)) y.le
  have r (i) (w : i ∈ D) : q i * f j i (L.count i) = (1-ε)*(f j i 1 + f j i 0) := by
    have g : B i * f j i (L.count i) = A * f j i (1-L.count i) :=
      flip_reweight f j L (b w)
    have l := e i w
    unfold q
    rw [div_mul_eq_mul_div,div_eq_iff y.ne',mul_assoc,add_mul,g]
    rcases (show L.count i = 0 ∨ L.count i = 1 by omega) with z|z <;> rw [z] <;> norm_num <;> ring
  have d (i) (w : i ∈ D) : 0 < f j i (L.count i) := by
    apply lt_of_le_of_ne (v _ _ _)
    intro eq
    exact y.ne' (prod_eq_zero (b w) eq.symm)
  refine ⟨j,prod_pos (fun i w => ?_),?_⟩
  · have k := d i w
    have l := e i w
    rcases (show L.count i = 0 ∨ L.count i = 1 by omega) with z|z <;> rw [z] at k <;>
      linarith [v j i 0,v j i 1]
  · have z := prod_congr (s₁ := D) (s₂ := D) rfl r
    rw [prod_mul_distrib,prod_mul_distrib,prod_const] at z
    unfold cubeTotal localProd
    rw [← z]
    exact mul_le_of_le_one_left (prod_nonneg fun _ _ => v _ _ _) (prod_of_mean D q qn m)

end
end GraphCounts.BitLayer.OnePass.Cut
