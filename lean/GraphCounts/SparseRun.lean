import GraphCounts.SparseNewton
import Mathlib.Algebra.Polynomial.BigOperators

namespace GraphCounts.BitLayer.Sparse
open Finset Polynomial

/-- A consecutive group of roots T-a, ..., T-a-l+1. -/
noncomputable def runPoly (T a l : ℕ) : ℤ[X] :=
  ∏ i ∈ range l, (C ((T:ℤ)-a-i) - X)

theorem run_degree (T a l : ℕ) : (runPoly T a l).natDegree ≤ l := by
  unfold runPoly
  apply (natDegree_prod_le _ _).trans
  calc
    _ ≤ ∑ _i ∈ range l, (1:ℕ) := by
      apply sum_le_sum
      intro i _
      exact (natDegree_sub_le _ _).trans (by rw [natDegree_C,natDegree_X]; decide)
    _ = _ := by simp

theorem abs_prod {J : Type} (s : Finset J) (f : J → ℤ) :
    (∏ j ∈ s, f j).natAbs = ∏ j ∈ s, (f j).natAbs := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [prod_insert hi,Int.natAbs_mul,ih,prod_insert hi]

theorem run_left {T a l x : ℕ} (h : x+a+l ≤ T) :
    ((runPoly T a l).eval (x:ℤ)).natAbs = l.factorial * (T-x-a).choose l := by
  rw [runPoly,eval_prod,abs_prod,← Nat.descFactorial_eq_factorial_mul_choose,
    Nat.descFactorial_eq_prod_range]
  apply prod_congr rfl
  intro i hi
  have := mem_range.mp hi
  rw [eval_sub,eval_C,eval_X]
  omega

theorem run_right {T a l s : ℕ} (h : s < a) (e : s ≤ T) :
    ((runPoly T a l).eval ((T-s:ℕ):ℤ)).natAbs =
      l.factorial * (a-s-1+l).choose l := by
  rw [runPoly,eval_prod,abs_prod,← Nat.ascFactorial_eq_factorial_mul_choose,
    Nat.ascFactorial_eq_prod_range]
  apply prod_congr rfl
  intro i hi
  rw [eval_sub,eval_C,eval_X]
  omega

theorem run_vanish {T a l s : ℕ} (h : a ≤ s) (u : s < a+l) (e : s ≤ T) :
    (runPoly T a l).eval ((T-s:ℕ):ℤ) = 0 := by
  rw [runPoly,eval_prod]
  apply prod_eq_zero (mem_range.mpr (show s-a < l by omega))
  rw [eval_sub,eval_C,eval_X]
  omega

end GraphCounts.BitLayer.Sparse
