import GraphCounts.SparseSlow

namespace GraphCounts.BitLayer.Sparse
open Finset
variable {D t w B : ℕ} {r : ℝ}

theorem energy_ceiling {L : AddSubgroup (Vec D t)} (le : ∀ b, rankAt L b ≤ w)
    (hr : 0 ≤ r) (hr' : r ≤ 1) : energy w r L ≤ w := by
  have h := weighted_rank (B := 0) (L := L) (a := fun _ : Fin w => 0) hr hr'
    (fun _ => Nat.zero_le _) (fun b => by simpa using le b)
  simpa using h

def rate (B : ℕ) (r : ℝ) := 1+(1-r)*r^B

theorem rate_pos (B : ℕ) (hr : 0 < r) (hr' : r ≤ 1) : 0 < rate B r :=
  add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (sub_nonneg.mpr hr') (by positivity))

theorem decay (P : ℕ → ℝ) (hr : 0 < r) (hr' : r ≤ 1) (start : P 0 ≤ w)
    (hs : ∀ i < t, rate B r * P (i+1) ≤ P i + (1-r)*w*r^t) :
    P t ≤ (w:ℝ)/(rate B r)^t + w*r^t/r^B := by
  let z := (w:ℝ)*r^t/r^B
  have fixed : rate B r*z = z + (1-r)*w*r^t := by
    unfold rate z
    have : r^B ≠ 0 := by positivity
    field_simp
  have hp := rate_pos B hr hr'
  have aux (n : ℕ) (hn : n ≤ t) : (P n-z) * rate B r ^ n ≤ w := by
    induction n with
    | zero =>
      rw [pow_zero,mul_one]
      exact (sub_le_self _ (by unfold z; positivity)).trans start
    | succ n ih =>
      have u : rate B r * (P (n+1)-z) ≤ P n-z := by
        rw [mul_sub,fixed]
        linarith [hs n hn]
      rw [pow_succ',← mul_assoc,mul_comm (P (n+1)-z)]
      exact (mul_le_mul_of_nonneg_right u (pow_nonneg hp.le n)).trans (ih (by omega))
  exact sub_le_iff_le_add.mp ((le_div_iff₀ (by positivity)).mpr (aux t le_rfl))

theorem potential_depth {L : AddSubgroup (Vec D t)} {b : ℕ} (bt : b ≤ t)
    (hw : 1 ≤ w) (hr : 0 < r) (hr' : r ≤ 1)
    (h : energy w r L ≤ (w:ℝ)/(rate B r)^t + w*r^t/r^B)
    (cutoff : (w:ℝ)/(rate B r)^t + w*r^t/r^B < r^b) :
    ∀ x ∈ L, deep b x := by
  intro x hx
  by_contra ne
  exact (not_lt_of_ge (energy_floor bt hw hr.le hr' hx ne)) (h.trans_lt cutoff)

end GraphCounts.BitLayer.Sparse
