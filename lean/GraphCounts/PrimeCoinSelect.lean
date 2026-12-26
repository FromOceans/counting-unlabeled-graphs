import GraphCounts.PrimeCoinLayer

/-! Independent thinning of the disjoint pairs. A generating function
at one half bounds the mass selecting fewer than m fair coins. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset Decode
open scoped Classical
noncomputable section


open Real

variable {ι : Type} [DecidableEq ι] {S : Finset ι} {p : ι → ℝ}

def selection (p : ι → ℝ) (S T : Finset ι) :=
  (∏ i ∈ T, p i) * ∏ i ∈ S \ T, (1-p i)

theorem selection_total (p : ι → ℝ) (S : Finset ι) :
    ∑ T ∈ S.powerset, selection p S T = 1 := by
  unfold selection
  rw [← prod_add]
  simp

theorem selection_pos (a : ∀ i ∈ S, 0 ≤ p i) (b : ∀ i ∈ S, p i ≤ 1)
    {T : Finset ι} (u : T ∈ S.powerset) : 0 ≤ selection p S T := by
  apply mul_nonneg (prod_nonneg fun i w => a i ((mem_powerset.mp u) w))
  exact prod_nonneg fun i w => sub_nonneg.mpr (b i (mem_sdiff.mp w).1)

theorem selection_moment (S : Finset ι) (p : ι → ℝ) :
    ∑ T ∈ S.powerset, (1/2:ℝ)^T.card * selection p S T =
      ∏ i ∈ S, (1-p i/2) := by
  have g (i : ι) : 1-p i/2 = (1/2)*p i+(1-p i) := by ring
  simp only [g,prod_add,prod_mul_distrib,prod_const,selection,mul_assoc]

theorem selection_tail (m : ℕ) (a : ∀ i ∈ S, 0 ≤ p i) (b : ∀ i ∈ S, p i ≤ 1) :
    ∑ T ∈ S.powerset.filter (fun T => T.card < m), selection p S T ≤
      2^m * exp (-(∑ i ∈ S, p i)/2) := by
  have g : (∏ i ∈ S, (1-p i/2)) ≤ exp (-(∑ i ∈ S, p i)/2) := by
    apply le_trans (b := ∏ i ∈ S, exp (-(p i/2)))
    · exact prod_le_prod (fun i w => by linarith [b i w]) (fun i _ => one_sub_le_exp_neg _)
    rw [← exp_sum,sum_neg_distrib]
    simp only [div_eq_mul_inv,sum_mul,neg_mul,le_refl]
  apply le_trans _ (mul_le_mul_of_nonneg_left g (by positivity : (0:ℝ) ≤ 2^m))
  rw [← selection_moment,mul_sum]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg
    (filter_subset (fun T : Finset ι => T.card < m) S.powerset)
    (fun T w _ => mul_nonneg (by positivity) (mul_nonneg (by positivity) (selection_pos a b w))))
  apply sum_le_sum
  intro T w
  obtain ⟨l,k⟩ := mem_filter.mp w
  rw [← mul_assoc]
  apply le_mul_of_one_le_left (selection_pos a b l)
  rw [div_pow,one_pow,← mul_div_assoc,mul_one,le_div_iff₀ (by positivity),one_mul]
  exact pow_le_pow_right₀ (by norm_num) k.le

end
end GraphCounts.BitLayer.OnePass.Cut
