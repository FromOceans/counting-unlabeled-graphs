import GraphCounts.PrimeRootBudget

/-! Normalizing independent coordinates gives mass at most one
on the set of all partitions. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset Decode
open scoped Classical
noncomputable section


open Real

variable {n s : ℕ} {f : Fin s → ℕ → ℕ → ℚ} {ε : ℚ} {w : ℕ → ℕ → ℝ}

def priorTotal (n : ℕ) (w : ℕ → ℕ → ℝ) :=
  ∏ i ∈ Icc 1 n, ∑ y ∈ range (n/i+1), w i y

def priorMass (w : ℕ → ℕ → ℝ) (p : Nat.Partition n) :=
  (∏ i ∈ Icc 1 n, w i (p.parts.toList.count i)) / priorTotal n w

theorem prior_sum (n : ℕ) (a : ∀ i ∈ Icc 1 n, ∀ y, 0 ≤ w i y) :
    ∑ p : Nat.Partition n, priorMass w p ≤ 1 := by
  let D := Icc 1 n
  let J := fun i => range (n/i+1)
  let I := (i : ℕ) → i ∈ D → ℕ
  let val : Nat.Partition n → I := fun p i _ => p.parts.toList.count i
  have u : Function.Injective val := by
    intro p q e
    by_contra h
    obtain ⟨i,w,b⟩ := count_decrease h
    exact b.ne (congrFun (congrFun e.symm i) w)
  have t : univ.image val ⊆ D.pi J := by
    intro z l
    obtain ⟨p,_,rfl⟩ := mem_image.mp l
    apply mem_pi.mpr
    intro i g
    exact menu_count_bound (parts_menu p) (by rw [Multiset.sum_toList,p.parts_sum]) g
  have g : (∑ p : Nat.Partition n, ∏ i ∈ D, w i (p.parts.toList.count i)) ≤ priorTotal n w := by
    unfold priorTotal
    rw [prod_sum (Icc 1 n) J w]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg t (fun _ _ _ =>
      prod_nonneg fun x _ => a _ x.property _))
    rw [sum_image u.injOn]
    apply sum_le_sum
    intro p _
    exact (prod_attach D (fun i => w i (p.parts.toList.count i))).symm.le
  unfold priorMass
  simp only [div_eq_mul_inv]
  rw [← sum_mul,← div_eq_mul_inv]
  by_cases z : priorTotal n w = 0
  · simp [z]
  have d : 0 < priorTotal n w := lt_of_le_of_ne
    (prod_nonneg fun i y => sum_nonneg fun k _ => a i y k) (Ne.symm z)
  exact (div_le_iff₀ d).mpr (by simpa using g)

theorem pick_prior (D : Finset ℕ) (A : Fin s → ℝ) (B : Fin s → ℕ → ℝ)
    (a : ∀ j, 0 ≤ A j) (b : ∀ j, ∀ i ∈ D, 0 ≤ B j i)
    (p : 0 < ∑ j, A j) (h : ∀ i ∈ D, ∑ j, B j i ≤ ∑ j, A j) :
    ∃ j, 0 < A j ∧ ∏ i ∈ D, B j i ≤ A j ^ D.card := by
  obtain ⟨j,v,k⟩ : ∃ j, 0 < A j ∧ ∑ i ∈ D, B j i ≤ D.card*A j := by
    by_contra! t
    obtain ⟨j,y⟩ : ∃ j, 0 < A j := by
      by_contra! z
      exact not_lt_of_ge (sum_nonpos fun j _ => z j) p
    have l : ∑ j, (D.card:ℝ)*A j < ∑ j, ∑ i ∈ D, B j i := by
      apply sum_lt_sum _ ⟨j,mem_univ _,t j y⟩
      intro r _
      by_cases c : 0 < A r
      · exact (t r c).le
      · rw [le_antisymm (le_of_not_gt c) (a r),mul_zero]
        exact sum_nonneg (b r)
    rw [← mul_sum,sum_comm] at l
    exact not_lt_of_ge (by simpa using sum_le_card_nsmul D _ _ h) l
  refine ⟨j,v,?_⟩
  have y : ∏ i ∈ D, (B j i/A j) ≤ 1 := by
    apply le_trans (b := ∏ i ∈ D, exp (B j i/A j-1))
    · apply prod_le_prod (fun i g => div_nonneg (b j i g) v.le)
      intro i _
      simpa using add_one_le_exp (B j i/A j-1)
    rw [← exp_sum,exp_le_one_iff,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,sub_nonpos]
    simp only [div_eq_mul_inv]
    rw [← sum_mul,← div_eq_mul_inv,div_le_iff₀ v]
    exact k
  rw [prod_div_distrib,prod_const,div_le_iff₀ (by positivity),one_mul] at y
  exact y

end
end GraphCounts.BitLayer.OnePass.Cut
