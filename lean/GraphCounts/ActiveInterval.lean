import GraphCounts.FirstBand

/-! Between successive window endpoints the active columns form an
interval. This lets one factor out a common binomial coefficient. -/
namespace GraphCounts.BitLayer.Triangle
open Taper

theorem penalty_step (d k : ℕ) (a : 0 < k) :
    penalty d (k+1) ≤ penalty d k + d := by
  let q := d/(k+1)
  let t := d%(k+1)
  have e : (k+1)*q+t = d := Nat.div_add_mod d _
  have b : t ≤ k := Nat.le_of_lt_succ (Nat.mod_lt _ (by omega))
  have u : t*(q+1) ≤ d := by
    rw [Nat.mul_add,Nat.mul_one]
    exact (Nat.add_le_add (Nat.mul_le_mul_right q (show t ≤ k+1 by omega)) le_rfl).trans_eq e
  change t*(k+1-t) ≤ _
  by_cases h : t+q < k
  · have r : d%k = t+q := by
      rw [show d = t+q+k*q by nlinarith only [e], Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h]
    rw [penalty,r]
    have f : k+1-t = (k-(t+q))+(q+1) := by omega
    rw [f,Nat.mul_add]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)) u
  · exact (Nat.mul_le_mul_left t (show k+1-t ≤ q+1 by omega)).trans
      (u.trans (Nat.le_add_left _ _))

theorem top_mono (d : ℕ) : Monotone (top d) := by
  apply monotone_nat_of_le_succ
  intro i
  unfold top sharpTop ceiling
  refine Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left _ ?_) _) ?_
  · unfold col; omega
  · apply Nat.div_le_div_right
    rw [Nat.succ_mul (i+1)]
    have := penalty_step d (i+1) (by omega)
    omega

theorem active_interval {d i j k h : ℕ} (a : i ≤ j) (b : j ≤ k)
    (u : active d i h) (v : active d k h) : active d j h :=
  ⟨(zeros_mono d b).trans v.1,u.2.trans_le (top_mono d a)⟩

end GraphCounts.BitLayer.Triangle
