import GraphCounts.PrimeLogPhi

/-! A finite generating function bound. No infinite products or
asymptotics of the partition function are needed. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset Decode
open scoped Classical
noncomputable section

open Real

theorem geo_cap {x : ℝ} (p : 0 < x) (m : ℕ) :
    ∑ j ∈ range m, exp (-(x*j)) ≤ 1+2/x^2 := by
  induction m with
  | zero => simp; positivity
  | succ m ih =>
    rw [sum_range_succ']
    simp only [Nat.cast_add,Nat.cast_one,mul_add,mul_one,neg_add,exp_add,Nat.cast_zero,
      mul_zero,neg_zero,exp_zero,← sum_mul]
    rw [exp_neg x,← div_eq_mul_inv]
    rw [← le_sub_iff_add_le]
    rw [div_le_iff₀ (exp_pos x)]
    apply ih.trans
    rw [add_sub_cancel_left]
    apply le_trans _ (mul_le_mul_of_nonneg_left (quadratic_le_exp_of_nonneg p.le)
      (show 0 ≤ 2/x^2 by positivity))
    field_simp
    nlinarith

def phiUnit (k : ℕ) (i : ℕ) (j : ℕ) := exp (-((i.totient:ℝ)/k*j))

theorem phi_unit_sum {k i : ℕ} (a : 0 < k) (p : 0 < i) (m : ℕ) :
    ∑ j ∈ range m, phiUnit k i j ≤ exp (logBump k i.totient) := by
  have b : (0:ℝ) < i.totient := by exact_mod_cast Nat.totient_pos.mpr p
  rw [logBump,exp_log (by positivity)]
  apply le_trans (geo_cap (x := (i.totient:ℝ)/k) (by positivity) m)
  exact le_of_eq (by field_simp)

theorem phi_unit_prod {n : ℕ} (k : ℕ) (p : Point n) :
    (∏ i, phiUnit k (i.val+1) (p i)) = exp (-((phiCharge p : ℝ)/k)) := by
  unfold phiUnit
  rw [← exp_sum,phiCharge,Nat.cast_sum,div_eq_mul_inv,sum_mul,sum_neg_distrib]
  apply congrArg exp
  apply congrArg Neg.neg
  apply sum_congr rfl
  intro i _
  rw [Nat.cast_mul]
  ring

theorem phi_partition_sum (k n b : ℕ) (a : 0 < k) :
    (∑ p ∈ grid n b, exp (-((phiCharge p : ℝ)/k))) ≤ exp (exp 6 * (16*k*log 2)) := by
  have u := prod_le_prod (s := (univ : Finset (Fin n)))
    (f := fun i => ∑ j ∈ range (b+1), phiUnit k (i.val+1) j)
    (fun i _ => sum_nonneg fun _ _ => (exp_pos _).le)
    (fun i _ => phi_unit_sum a (Nat.succ_pos i.val) (b+1))
  rw [prod_univ_sum (fun _ : Fin n => range (b+1))
    (fun i j => phiUnit k (i.val+1) j),← exp_sum] at u
  simp only [phi_unit_prod] at u
  exact u.trans (exp_le_exp.mpr (log_phi_total k n))

theorem phi_card_exp {b k : ℕ} (n : ℕ) (a : 0 < k) (h : b ≤ k^2) :
    ((phiBall n b).card : ℝ) ≤ exp ((1+16*exp 6*log 2)*k) := by
  have v : ((phiBall n b).card : ℝ) * exp (-(k:ℝ)) ≤ exp (exp 6 * (16*k*log 2)) := by
    apply le_trans _ (phi_partition_sum k n b a)
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (s := phiBall n b)
      (filter_subset _ _) (fun _ _ _ => (exp_pos _).le))
    rw [← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro p u
    apply exp_le_exp.mpr
    apply neg_le_neg
    rw [div_le_iff₀ (by positivity),← sq]
    exact_mod_cast (phiBall_iff.mp u).trans h
  apply le_of_mul_le_mul_right _ (exp_pos (-(k:ℝ)))
  rw [← exp_add,show (1+16*exp 6*log 2)*k + -(k:ℝ) = exp 6 * (16*k*log 2) by ring]
  exact v

end
end GraphCounts.BitLayer.OnePass.Cut
