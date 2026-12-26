import GraphCounts.PrimeCenterNodes

/-! Recover the constant moment with a zero node. The only extra
moment needed occurs when there are no ones. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset Decode
open scoped Classical
noncomputable section


variable {d s : ℕ}

def centerPoint (d : ℕ) : Fin (d+2) → ℚ := Fin.cases 0 (centeredNode d)

def centerWeight (d k : ℕ) (j : Fin (d+1)) : ℚ :=
  if k ≤ d then centeredDual d (d-k) j / centeredNode d j ^ 2 else 0

def centerRow (d k : ℕ) : Fin (d+2) → ℚ :=
  Fin.cases ((if k = d+2 then 1 else 0) - ∑ j, centerWeight d k j) (centerWeight d k)

def centerTerm (d k s : ℕ) (j : Fin (d+2)) : ℚ :=
  centerRow d k j * centerPoint d j ^ s

theorem center_exact (p : 0 < d) (k : ℕ) (h : s ≠ 1) (z : k+s ≤ d+3) :
    ∑ j, centerTerm d k s j = if d+2 = k+s then 1 else 0 := by
  rw [Fin.sum_univ_succ]
  by_cases y : s = 0
  · simp [y,centerTerm,centerRow,eq_comm]
  have a (j : Fin (d+1)) :
      centerTerm d k s j.succ =
      if k ≤ d then centeredDual d (d-k) j * centeredNode d j ^ (s-2) else 0 := by
    simp only [centerTerm,centerRow,centerPoint,Fin.cases_succ,centerWeight]
    rw [show centeredNode d j ^ s = centeredNode d j ^ 2 * centeredNode d j ^ (s-2) by
      rw [← pow_add,show 2+(s-2) = s by omega]]
    split
    · rw [← mul_assoc,div_mul_cancel₀ _ (pow_ne_zero _ (centered_ne p j))]
    · simp
  have b : centerTerm d k s 0 = 0 := by simp [centerTerm,centerPoint,y]
  simp only [b,zero_add,a]
  by_cases v : k ≤ d
  · simp only [if_pos v]
    by_cases w : s-2 < d+1
    · rw [centered_moment p _ w]
      split_ifs <;> first | rfl | omega
    · rw [show s-2 = d+1 by omega,show d-k = d by omega,centered_extra p,if_neg (by omega)]
  · simp [v,show d+2 ≠ k+s by omega]

end
end GraphCounts.BitLayer.OnePass.Cut
