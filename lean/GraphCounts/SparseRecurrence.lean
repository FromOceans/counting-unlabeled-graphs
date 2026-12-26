import GraphCounts.SparsePotential

namespace GraphCounts.BitLayer.Sparse
open Finset
variable {I : Type} [DecidableEq I] {D t w B : ℕ} {r : ℝ} {is : List I}

omit [DecidableEq I] in
theorem level_le (is : List I) (g : I → Vec D t) (f : Vec D t →+ RingAt t) :
    level is g f ≤ t := by
  unfold level
  split
  · exact le_rfl
  · next j _ _ => exact j.isLt.le

theorem energy_row (all : ∀ i, i ∈ is) (g : I → Vec D t) (f : Vec D t →+ RingAt t)
    (hf : ∀ b < t, ∀ x, deep (b+1) x → 2^(b+1) ∣ (f x).val)
    (w : ℕ) (hr : 0 ≤ r) (hr' : r ≤ 1) :
    (1-r)*r^level is g f ≤ energy w r (span g) - energy w r (span (advance is g f)) +
      (1-r)*r^t := by
  unfold advance level
  cases e : pick is g f with
  | none => simp
  | some jp =>
    obtain ⟨j,p⟩ := jp
    have s : stage (span g) (j.val+1) ≤ (rowAt f j).ker := by
      intro x hx
      change reduceAt j (f x) = 0
      rw [← ZMod.val_eq_zero,reduce_val]
      exact Nat.mod_eq_zero_of_dvd (hf j.val j.isLt _ hx.2)
    have a := energy_drop (picked all e).1 j.isLt s w hr hr'
    have z := mul_nonneg (sub_nonneg.mpr hr') (pow_nonneg hr t)
    dsimp only
    linarith

variable (all : ∀ i, i ∈ is) (g : I → Vec D t) (f : ℕ → Vec D t →+ RingAt t)

def depths (is : List I) (g : I → Vec D t) (f : ℕ → Vec D t →+ RingAt t)
    (n : ℕ) := level is (basis is g f n) (f n)

include all
theorem observed_depth {i n : ℕ} (hi : i < n) (x : Vec D t)
    (hx : x ∈ span (basis is g f n)) : 2^depths is g f i ∣ (f i x).val := by
  have e : x ∈ span (basis is g f (i+1)) := nested is g f hi hx
  rw [basis] at e
  exact level_dvd all _ _ e

/-- One complete block, assuming only that the rows preserve divisibility
and inversion costs at most B binary digits on the initial subgroup. -/
theorem recurrence (n : ℕ) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hf : ∀ i b, b < t → ∀ x, deep (b+1) x → 2^(b+1) ∣ (f i x).val)
    (le : ∀ b, rankAt (span (basis is g f (n+w))) b ≤ w)
    (detect : ∀ b, b+B < t → ∀ x ∈ span g,
      (∀ i : Fin w, 2^(b+B+1) ∣ (f (n+i.val) x).val) → deep (b+1) x) :
    (1+(1-r)*r^B) * energy w r (span (basis is g f (n+w))) ≤
      energy w r (span (basis is g f n)) + (1-r)*w*r^t := by
  let P := fun i => energy w r (span (basis is g f (n+i)))
  let a := fun i : Fin w => depths is g f (n+i.val)
  have bound (i : Fin w) : a i ≤ t := level_le _ _ _
  have e := block_rank (L := span (basis is g f (n+w))) (B := B)
    (fun i : Fin w => f (n+i.val)) a
    (fun i => observed_depth all g f (Nat.add_lt_add_left i.isLt n))
    (fun b h x hx => detect b h x (show x ∈ span g from
      (by simpa only [basis] using
        (show x ∈ span (basis is g f 0) from nested is g f (Nat.zero_le _) hx)))) le bound
  have u := mul_le_mul_of_nonneg_left (weighted_rank hr hr' bound e) (sub_nonneg.mpr hr')
  have v (i : Fin w) : (1-r)*r^a i ≤ (P i.val - P (i.val+1)) + (1-r)*r^t := by
    unfold P a depths
    rw [← Nat.add_assoc n i.val 1,basis]
    exact energy_row all _ _ (hf _) w hr hr'
  have s := sum_le_sum (s := univ) (fun i _ => v i)
  rw [← mul_sum,sum_add_distrib,Fin.sum_univ_eq_sum_range (fun i => P i-P (i+1)),
    sum_range_sub',sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at s
  unfold P at s
  rw [add_zero] at s
  linarith

end GraphCounts.BitLayer.Sparse
