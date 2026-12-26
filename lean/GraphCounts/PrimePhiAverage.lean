import GraphCounts.PrimePhiMass
import GraphCounts.PrimeQuantize

/-! A uniform second moment estimate for the inverse totient ratio. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset Decode
open scoped Classical
noncomputable section


def invPhiSq (i : ℕ) : ℝ := ((i:ℝ)/i.totient)^2

theorem phi_load_cap (X : ℕ) : phiLoad (smallPrimes X) ≤ 6 := by
  have sub : smallPrimes X ⊆ Icc 2 X := by
    intro p hp
    obtain ⟨u,v⟩ := mem_filter.mp hp
    exact mem_Icc.mpr ⟨v.two_le,Nat.le_of_lt_succ (mem_range.mp u)⟩
  have s (n : ℕ) (l : 0 < n) :
      (∑ p ∈ Icc 2 n, (6/((p:ℝ)-1)-6/p)) = 6-6/(n:ℝ) := by
    induction n,l using Nat.le_induction with
    | base => norm_num
    | succ n h ih =>
      rw [sum_Icc_succ_top (by omega),ih,Nat.cast_succ,add_sub_cancel_right]
      ring
  by_cases v : 0 < X
  · unfold phiLoad
    apply le_trans (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by unfold primeAdd; positivity))
    apply le_trans _ ((s X v).le.trans (sub_le_self _ (by positivity)))
    apply sum_le_sum
    intro p hp
    have a : (2:ℝ) ≤ p := by exact_mod_cast (mem_Icc.mp hp).1
    have b : (0:ℝ) < p-1 := by linarith
    have c : (0:ℝ) < p := by linarith
    unfold primeAdd
    field_simp
    linarith
  · have e : smallPrimes X = ∅ := eq_empty_of_forall_notMem fun i hi => by
      have := mem_Icc.mp (sub hi)
      omega
    simp [e,phiLoad]

theorem invPhi_bound {i X : ℕ} (l : 0 < i) (h : i ≤ X) :
    invPhiSq i ≤ phiTilt (smallPrimes X) i := by
  have f : (smallPrimes X).filter (· ∣ i) = i.primeFactors := by
    ext p
    simp only [smallPrimes,mem_filter,mem_range,Nat.mem_primeFactors]
    exact ⟨fun w => ⟨w.1.2,w.2,l.ne'⟩,fun w =>
      ⟨⟨Nat.lt_succ_of_le ((Nat.le_of_dvd l w.2.1).trans h),w.1⟩,w.2.1⟩⟩
  have y : (i.totient:ℝ)*(∏ p ∈ i.primeFactors, (p:ℝ)) =
      i * ∏ p ∈ i.primeFactors, (↑(p-1) : ℝ) := by
    simpa only [Nat.cast_mul,Nat.cast_prod] using congrArg (Nat.cast (R := ℝ))
      (Nat.totient_mul_prod_primeFactors i)
  have u : 0 < (i.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr l
  have v : 0 < ∏ p ∈ i.primeFactors, (↑(p-1) : ℝ) := by
    apply prod_pos
    intro p hp
    have := (Nat.mem_primeFactors.mp hp).1.two_le
    exact_mod_cast (show 0 < p-1 by omega)
  rw [invPhiSq,show (i:ℝ)/i.totient =
      (∏ p ∈ i.primeFactors, (p:ℝ))/(∏ p ∈ i.primeFactors, (↑(p-1) : ℝ)) by
        rw [div_eq_div_iff u.ne' v.ne',← y,mul_comm],
      div_pow,div_le_iff₀ (by positivity)]
  unfold phiTilt
  rw [← prod_filter,f,← prod_pow,← prod_pow,← prod_mul_distrib]
  apply prod_le_prod (fun _ _ => sq_nonneg _)
  intro p hp
  have r := (Nat.mem_primeFactors.mp hp).1.two_le
  have a : (2:ℝ) ≤ p := by exact_mod_cast r
  have b : (0:ℝ) < p := by linarith
  rw [Nat.cast_sub (by omega),Nat.cast_one,primeAdd]
  field_simp
  nlinarith [sq_nonneg ((p:ℝ)-2)]

theorem phi_average (X : ℕ) :
    ∑ i ∈ Icc 1 X, invPhiSq i ≤ X * Real.exp 6 := by
  apply le_trans _ ((phiMass_le (S := smallPrimes X)
    (fun _ h => (mem_filter.mp h).2) X).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (phi_load_cap X)) (by positivity)))
  exact sum_le_sum fun _ h => invPhi_bound (mem_Icc.mp h).1 (mem_Icc.mp h).2

end
end GraphCounts.BitLayer.OnePass.Cut
