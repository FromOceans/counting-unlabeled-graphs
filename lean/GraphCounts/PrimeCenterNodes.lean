import GraphCounts.PrimeCancellation

/-! Nonzero interpolation nodes with zero sum cancel an extra moment.
Only the top coefficient needs the extra degree of exactness. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset Decode
open scoped Classical
noncomputable section


open Polynomial

def centeredNode (d : ℕ) : Fin (d+1) → ℚ :=
  Fin.cases (-(∑ j : Fin d, posNode j)) posNode

variable {d : ℕ}

theorem centered_sum (d : ℕ) : ∑ j, centeredNode d j = 0 := by
  rw [Fin.sum_univ_succ]
  simp [centeredNode]

theorem centered_left (p : 0 < d) : centeredNode d 0 < 0 := by
  simp only [centeredNode,Fin.cases_zero,neg_neg_iff_pos]
  exact sum_pos (fun j _ => by unfold posNode; positivity) ⟨⟨0,p⟩,mem_univ _⟩

theorem centered_ne (p : 0 < d) (j : Fin (d+1)) : centeredNode d j ≠ 0 := by
  cases j using Fin.cases with
  | zero => exact (centered_left p).ne
  | succ j => simp only [centeredNode,Fin.cases_succ,posNode]; positivity

theorem centered_inj (p : 0 < d) : Function.Injective (centeredNode d) := by
  have b (j : Fin d) : centeredNode d 0 ≠ centeredNode d j.succ := by
    apply ne_of_lt
    exact (centered_left p).trans (by simp only [centeredNode,Fin.cases_succ,posNode]; positivity)
  intro i j e
  cases i using Fin.cases <;> cases j using Fin.cases
  · rfl
  · exact (b _ e).elim
  · exact (b _ e.symm).elim
  · simp only [centeredNode,Fin.cases_succ,posNode,add_left_inj] at e
    exact congrArg Fin.succ (Fin.ext (by exact_mod_cast e))

def centeredDual (d t : ℕ) (j : Fin (d+1)) : ℚ :=
  (Lagrange.basis univ (centeredNode d) j).coeff t

theorem centered_interpolate (p : 0 < d) (t y : ℕ) (f : ℚ[X])
    (a : f.degree < ↑(d+1 : ℕ)) (b : ∀ j, f.eval (centeredNode d j) = centeredNode d j ^ y) :
    ∑ j, centeredDual d t j * centeredNode d j ^ y = f.coeff t := by
  have k := Lagrange.eq_interpolate_of_eval_eq (fun j => centeredNode d j ^ y)
    (f := f) ((centered_inj p).injOn (s := ↑(univ : Finset (Fin (d+1)))))
    (by simpa using a) (fun j _ => b j)
  rw [Lagrange.interpolate_apply] at k
  have u := congrArg (lcoeff ℚ t) k
  rw [map_sum] at u
  simp only [lcoeff_apply,coeff_C_mul] at u
  rw [u]
  exact sum_congr rfl fun _ _ => mul_comm _ _

theorem centered_moment (p : 0 < d) {y : ℕ} (t : ℕ) (a : y < d+1) :
    ∑ j, centeredDual d t j * centeredNode d j ^ y = if t = y then 1 else 0 := by
  rw [centered_interpolate p t y (X^y) (by rw [degree_X_pow]; exact_mod_cast a)
    (by intro; simp),coeff_X_pow]

theorem centered_extra (p : 0 < d) :
    ∑ j, centeredDual d d j * centeredNode d j ^ (d+1) = 0 := by
  let P := Lagrange.nodal univ (centeredNode d)
  have g : P.degree = ↑(d+1 : ℕ) := by simp [P,Lagrange.degree_nodal]
  have z : P.coeff d = 0 := by
    have v := prod_X_sub_C_coeff_card_pred univ (centeredNode d) (by simp)
    simpa [P,Lagrange.nodal,centered_sum] using v
  have m : P.Monic := monic_prod_X_sub_C _ _
  have u := degree_sub_lt ((degree_X_pow (R := ℚ) (d+1)).trans g.symm)
    (by simp) (by rw [leadingCoeff_X_pow,m.leadingCoeff])
  rw [degree_X_pow] at u
  have b (j : Fin (d+1)) : eval (centeredNode d j) (X^(d+1)-P) =
      centeredNode d j ^ (d+1) := by
    rw [eval_sub,eval_pow,eval_X,sub_eq_self]
    unfold P Lagrange.nodal
    rw [eval_prod]
    exact prod_eq_zero (mem_univ j) (by simp)
  rw [centered_interpolate p d (d+1) _ u b,coeff_sub,z,coeff_X_pow]
  simp

end
end GraphCounts.BitLayer.OnePass.Cut
