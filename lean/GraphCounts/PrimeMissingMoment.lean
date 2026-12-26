import GraphCounts.PrimeSupportScale

/-! The total weight after removing all ones can be zero or at least
two. Missing degree one saves a node in the interpolation formula. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset Decode
open scoped Classical
noncomputable section


open Polynomial

def posNode {d : ℕ} (j : Fin d) : ℚ := j.val+1

def momentDual (d t : ℕ) (j : Fin d) : ℚ :=
  (Lagrange.basis univ posNode j).coeff t

theorem positive_moments {d y : ℕ} (t : ℕ) (a : y < d) :
    ∑ j : Fin d, momentDual d t j * posNode j ^ y = if t = y then 1 else 0 := by
  have i : Set.InjOn (@posNode d) (↑(univ : Finset (Fin d))) := by
    intro x _ z _ h
    unfold posNode at h
    exact Fin.ext (by exact_mod_cast add_right_cancel h)
  have k := Lagrange.eq_interpolate (f := (X : ℚ[X])^y) i (by
    rw [degree_X_pow,card_univ,Fintype.card_fin]
    exact_mod_cast a)
  rw [Lagrange.interpolate_apply] at k
  have u := congrArg (lcoeff ℚ t) k
  rw [map_sum] at u
  simp only [lcoeff_apply,coeff_X_pow,coeff_C_mul,eval_pow,eval_X] at u
  rw [u]
  exact sum_congr rfl fun _ _ => mul_comm _ _

def nonzeroDual (d k : ℕ) (j : Fin d) : ℚ :=
  if k+2 ≤ d+1 then momentDual d (d+1-(k+2)) j / posNode j ^ 2 else 0

def missingDual (d k : ℕ) : Fin (d+1) → ℚ :=
  Fin.cases ((if k = d+1 then 1 else 0) - ∑ j, nonzeroDual d k j) (nonzeroDual d k)

theorem missing_moment {d s : ℕ} (k : ℕ) (h : s ≠ 1) (z : s ≤ d+1) :
    ∑ j : Fin (d+1), missingDual d k j * samplePoint j ^ s =
      if k+s = d+1 then 1 else 0 := by
  rw [Fin.sum_univ_succ]
  by_cases y : s = 0
  · simp [y,missingDual]
  have eq : s = 2+(s-2) := by omega
  have p (j : Fin d) :
      missingDual d k j.succ * samplePoint j.succ ^ s =
      if k+2 ≤ d+1 then momentDual d (d+1-(k+2)) j * posNode j ^ (s-2) else 0 := by
    have t : samplePoint j.succ = posNode j := by simp [samplePoint,posNode]
    have u : posNode j ≠ 0 := by unfold posNode; positivity
    rw [t,show posNode j ^ s = posNode j ^ 2 * posNode j ^ (s-2) by
      rw [← pow_add,← eq]]
    simp only [missingDual,Fin.cases_succ,nonzeroDual]
    split
    · rw [← mul_assoc,div_mul_cancel₀ _ (pow_ne_zero _ u)]
    · simp
  have zero : samplePoint (0 : Fin (d+1)) = 0 := by simp [samplePoint]
  simp only [zero,zero_pow y,mul_zero,zero_add,p]
  by_cases a : k+2 ≤ d+1
  · simp only [if_pos a]
    rw [positive_moments _ (by omega : s-2 < d)]
    split_ifs <;> first | rfl | omega
  · simp [a,show k+s ≠ d+1 by omega]

end
end GraphCounts.BitLayer.OnePass.Cut
