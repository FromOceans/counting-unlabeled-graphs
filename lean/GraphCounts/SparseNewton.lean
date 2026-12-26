import GraphCounts.SparseRectangle
import Mathlib.Algebra.Group.ForwardDiff

/-! Integral Newton coefficients of a polynomial with a common divisor
on a short initial segment. -/
namespace GraphCounts.BitLayer.Sparse
open Finset Polynomial fwdDiff

def newton (P : ℤ[X]) (i : ℕ) := (Δ_[(1:ℤ)]^[i] P.eval) 0

theorem newton_dvd {P : ℤ[X]} {i : ℕ} {c : ℤ}
    (h : ∀ j ≤ i, c ∣ P.eval (j:ℤ)) : c ∣ newton P i := by
  rw [newton,fwdDiff_iter_eq_sum_shift]
  apply Finset.dvd_sum
  intro j hj
  simp only [nsmul_eq_mul,zsmul_eq_mul,mul_one,zero_add]
  exact dvd_mul_of_dvd_right (h j (Nat.le_of_lt_succ (mem_range.mp hj))) _

theorem newton_eval {P : ℤ[X]} {w : ℕ} (hw : P.natDegree < w) (n : ℕ) :
    P.eval (n:ℤ) = ∑ i ∈ range w, (n.choose i : ℤ)*newton P i := by
  have e := shift_eq_sum_fwdDiff_iter (1:ℤ) P.eval n 0
  simp only [nsmul_eq_mul,mul_one,zero_add] at e
  rw [e]
  change ∑ i ∈ range (n+1), (n.choose i : ℤ)*newton P i = _
  rcases le_total (n+1) w with h|h
  · apply sum_subset (range_mono h)
    intro i _ hi
    rw [mem_range] at hi
    rw [Nat.choose_eq_zero_of_lt (by omega),Nat.cast_zero,zero_mul]
  · symm
    apply sum_subset (range_mono h)
    intro i _ hi
    rw [mem_range] at hi
    rw [newton,Polynomial.fwdDiff_iter_eq_zero_of_degree_lt
      (show P.natDegree < i by omega),Pi.zero_apply,mul_zero]

theorem weighted_dvd {J : Type} (S : Finset J) (n : J → ℕ) (x : J → ℤ)
    {P : ℤ[X]} {w : ℕ} {c m : ℤ} (hw : P.natDegree < w)
    (hc : ∀ j < w, c ∣ P.eval (j:ℤ))
    (hm : ∀ i < w, m ∣ ∑ k ∈ S, ((n k).choose i : ℤ)*x k) :
    c*m ∣ ∑ k ∈ S, P.eval (n k : ℤ)*x k := by
  simp_rw [newton_eval hw,sum_mul]
  rw [sum_comm]
  apply Finset.dvd_sum
  intro i hi
  have h := mem_range.mp hi
  have e := mul_dvd_mul (newton_dvd (P := P) (i := i)
    (fun j hj => hc j (by omega))) (hm i h)
  rw [mul_sum] at e
  convert e using 1
  apply sum_congr rfl
  intro k _
  ring

end GraphCounts.BitLayer.Sparse
