import GraphCounts.PrimeLogSlide

/-! Use the prefix average to weight any nonnegative decreasing profile. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset Decode
open scoped Classical
noncomputable section

open Real

theorem icc_as_range (f : ℕ → ℝ) (n : ℕ) :
    ∑ j ∈ Icc 1 n, f j = ∑ j ∈ range n, f (j+1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_Icc_succ_top (by omega),ih,sum_range_succ]

theorem phi_abel (n : ℕ) (f : ℕ → ℝ) (p : ∀ j < n, 0 ≤ f j)
    (d : ∀ i j, i ≤ j → j < n → f j ≤ f i) :
    (∑ i ∈ range n, invPhiSq (i+1)*f i) ≤ exp 6 * ∑ i ∈ range n, f i := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    let g := fun i => f i-f n
    have v := ih g (fun j hj => sub_nonneg.mpr (d j n hj.le (by omega)))
      (fun i j l u => sub_le_sub_right (d i j l (by omega)) _)
    have b := phi_average (n+1)
    rw [icc_as_range] at b
    have t := mul_le_mul_of_nonneg_right b (p n (by omega))
    simp only [g,mul_sub,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,← sum_mul] at v
    rw [sum_range_succ,sum_range_succ]
    rw [sum_range_succ,Nat.cast_succ] at t
    linarith

def logBump (k i : ℕ) := log (1+2*((k:ℝ)/i)^2)

theorem bump_slide (k j : ℕ) :
    logBump k (j+1) ≤ 2*(slide (4*k) j - slide (4*k) (4*k+j)) := by
  let x := (j:ℝ)+1
  let y := (k:ℝ)
  have hx : 0 < x := by unfold x; positivity
  have hy : 0 ≤ y := by unfold y; positivity
  have p : 1+2*(y/x)^2 ≤ (((x+4*y)/x)/((x+4*y+4*y)/(x+4*y)))^2 := by
    field_simp
    nlinarith only [show 0 ≤ x^2*y^2 by positivity,show 0 ≤ x*y^3 by positivity,
      show 0 ≤ y^4 by positivity]
  have h := log_le_log (by positivity) p
  rw [log_pow,log_div (by positivity) (by positivity),Nat.cast_ofNat] at h
  simp only [logBump,slide,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one]
  rw [show 4*(k:ℝ)+j+1 = (j:ℝ)+1+4*k by ring]
  exact h

theorem bump_sum (k n : ℕ) :
    (∑ j ∈ range n, logBump k (j+1)) ≤ 16*k*log 2 := by
  apply le_trans (sum_le_sum (fun i _ => bump_slide k i))
  rw [← mul_sum]
  have a := slide_total (4*k) n
  push_cast at a
  linarith

end
end GraphCounts.BitLayer.OnePass.Cut
