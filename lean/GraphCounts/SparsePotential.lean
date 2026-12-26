import GraphCounts.SparseDrop

namespace GraphCounts.BitLayer.Sparse
open Finset
variable {D t w B : ℕ} {r : ℝ}

/-- A basis-free version of the sum of r raised to the individual depths. -/
noncomputable def energy (w : ℕ) (r : ℝ) (L : AddSubgroup (Vec D t)) : ℝ :=
  w*r^t + (1-r) * ∑ b ∈ range t, (rankAt L b : ℝ) * r^b

theorem weight_tail (r : ℝ) (B a t : ℕ) :
    r^(t+B) + (1-r) * ∑ b ∈ range t, (if a ≤ b+B then r^(b+B) else 0) =
      r^(min (t+B) (max a B)) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [sum_range_succ,Nat.succ_add,pow_succ]
    by_cases h : a ≤ t+B
    · have le : max a B ≤ t+B := by omega
      rw [if_pos h,min_eq_right (by omega : max a B ≤ (t+B).succ)]
      rw [min_eq_right le] at ih
      linarith
    · rw [if_neg h,min_eq_left (by omega : (t+B).succ ≤ max a B)]
      have e : ∑ b ∈ range t, (if a ≤ b+B then r^(b+B) else 0) = 0 := by
        apply sum_eq_zero
        intro b hb
        rw [if_neg (by have := mem_range.mp hb; omega)]
      rw [e,pow_succ]
      ring

theorem weighted_rank {L : AddSubgroup (Vec D t)} {a : Fin w → ℕ}
    (hr : 0 ≤ r) (hr' : r ≤ 1) (cap : ∀ i, a i ≤ t)
    (h : ∀ b, rankAt L b ≤ (univ.filter fun i => a i ≤ b+B).card) :
    r^B * energy w r L ≤ ∑ i, r^a i := by
  have hb (b : ℕ) : (rankAt L b : ℝ) * r^(b+B) ≤
      ∑ i, if a i ≤ b+B then r^(b+B) else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h b) (by positivity)
  calc
    _ = (w:ℝ) * r^(t+B) + (1-r) * ∑ b ∈ range t, (rankAt L b : ℝ) * r^(b+B) := by
        simp only [energy,pow_add,← mul_assoc,← sum_mul]
        ring
    _ ≤ (w:ℝ) * r^(t+B) + (1-r) * ∑ b ∈ range t,
        ∑ i, if a i ≤ b+B then r^(b+B) else 0 := by
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (sum_le_sum (fun b _ => hb b)) (sub_nonneg.mpr hr'))
    _ = ∑ i, r^(min (t+B) (max (a i) B)) := by
      rw [sum_comm]
      simp_rw [← weight_tail r]
      rw [sum_add_distrib,sum_const,← mul_sum,card_univ,Fintype.card_fin,nsmul_eq_mul]
    _ ≤ _ := sum_le_sum fun i _ => pow_le_pow_of_le_one hr hr' (by have := cap i; omega)

theorem energy_drop {I : Type} [DecidableEq I] {g : I → Vec D t}
    {f : Vec D t →+ RingAt (B+1)} {p : I} (a : Pivot g f p) (lt : B < t)
    (stop : stage (span g) (B+1) ≤ f.ker) (w : ℕ) (hr : 0 ≤ r) (hr' : r ≤ 1) :
    energy w r (span (step g f p)) + (1-r)*r^B ≤ energy w r (span g) := by
  obtain ⟨c,hc,h⟩ := single_drop a stop
  unfold energy
  simp only [h,Nat.cast_add,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,add_mul,ite_mul,
    one_mul,zero_mul,sum_add_distrib,sum_ite_eq,if_pos (mem_range.mpr (hc.trans_lt lt))]
  have e := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr hr' hc) (sub_nonneg.mpr hr')
  linarith

end GraphCounts.BitLayer.Sparse
