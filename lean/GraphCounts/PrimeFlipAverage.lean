import GraphCounts.PrimeBorderPositive
import Mathlib.Analysis.SpecialFunctions.Exp

/-! Select one positive term with small total mass on the one-coordinate
neighbors of a valid input. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset Decode
open scoped Classical
noncomputable section


variable {n s : ℕ} {f : Fin s → ℕ → ℕ → ℚ} {ε : ℚ} {D T : Finset ℕ} {L : List ℕ}

theorem positive_average (A B : Fin s → ℚ) (P Q : ℚ)
    (a : ∀ j, 0 ≤ A j) (b : ∀ j, 0 ≤ B j)
    (p : 0 < P) (q : 0 ≤ Q) (u : P ≤ ∑ j, A j) (v : ∑ j, B j ≤ Q) :
    ∃ j, 0 < A j ∧ P*B j ≤ Q*A j := by
  by_contra! h
  obtain ⟨r,c⟩ : ∃ r, 0 < A r := by
    by_contra! y
    exact not_lt_of_ge (sum_nonpos fun j _ => y j) (p.trans_le u)
  have w : (∑ j, Q*A j) < ∑ j, P*B j := by
    apply sum_lt_sum _ ⟨r,mem_univ r,h r c⟩
    intro j _
    by_cases y : 0 < A j
    · exact (h j y).le
    · rw [le_antisymm (le_of_not_gt y) (a j),mul_zero]
      exact mul_nonneg p.le (b j)
  rw [← mul_sum,← mul_sum] at w
  exact not_lt_of_ge ((mul_le_mul_of_nonneg_left v p.le).trans
    ((mul_comm P Q).le.trans (mul_le_mul_of_nonneg_left u q))) w

theorem prod_of_mean (D : Finset ℕ) (a : ℕ → ℚ) (b : ∀ i ∈ D, 0 ≤ a i)
    (c : ∑ i ∈ D, a i ≤ (D.card:ℚ)) :
    ∏ i ∈ D, a i ≤ 1 := by
  have r : ∑ i ∈ D, (a i : ℝ) ≤ (D.card:ℝ) := by exact_mod_cast c
  have y : (∏ i ∈ D, (a i : ℝ)) ≤ 1 := by
    calc
      _ ≤ ∏ i ∈ D, Real.exp (a i-1) := by
        apply prod_le_prod (fun i hi => by exact_mod_cast b i hi)
        intro i _
        simpa using Real.add_one_le_exp ((a i : ℝ)-1)
      _ ≤ 1 := by
        rw [← Real.exp_sum,Real.exp_le_one_iff,sum_sub_distrib]
        simpa using sub_nonpos.mpr r
  exact_mod_cast y

def flipList (i : ℕ) (L : List ℕ) :=
  exchange i L (List.replicate (1-L.count i) i)

theorem flip_choice (h : TestsWithin n ε f) (a : 0 ≤ ε) (p : ε < 1)
    (v : ∀ j i k, 0 ≤ f j i k) (b : D ⊆ Icc 1 n)
    (u : OnMenu n L) (x : L.sum = n) :
    ∃ j, 0 < localProd f (Icc 1 n) L j ∧
      (1-ε)*(∑ i ∈ D, localProd f (Icc 1 n) (flipList i L) j) ≤
        D.card*ε * localProd f (Icc 1 n) L j := by
  have y (i) (w : i ∈ D) : productValue f n (flipList i L) ≤ ε := by
    have t := mem_Icc.mp (b w)
    have g : OnMenu n (List.replicate (1-L.count i) i) := by
      intro k z; rw [(List.mem_replicate.mp z).2]; exact t
    have l := h _ (exchange_menu u g i)
    have ne : L.count i ≠ (List.replicate (1-L.count i) i).count i := by simp; omega
    rw [if_neg (Ne.symm (exchange_weight x t.1 ne)),sub_zero] at l
    exact (le_abs_self _).trans l
  apply positive_average (fun j => localProd f (Icc 1 n) L j)
    (fun j => ∑ i ∈ D, localProd f (Icc 1 n) (flipList i L) j)
  · exact fun j => prod_nonneg (fun _ _ => v _ _ _)
  · exact fun j => sum_nonneg fun _ _ => prod_nonneg (fun _ _ => v _ _ _)
  · linarith
  · positivity
  · have g := h L u
    rw [x,if_pos rfl,abs_le] at g
    change 1-ε ≤ productValue f n L
    linarith
  · rw [sum_comm]
    simpa only [nsmul_eq_mul] using sum_le_card_nsmul D
      (fun i => productValue f n (flipList i L)) ε y

end
end GraphCounts.BitLayer.OnePass.Cut
