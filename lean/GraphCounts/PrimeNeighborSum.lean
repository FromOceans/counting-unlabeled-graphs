import GraphCounts.PrimeNeighborWeights

/-! Off-diagonal replacement weights have total at most six times
the weight of the partition. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset Decode
open scoped Classical
noncomputable section


open Real
variable {n s : ℕ} {f : Fin s → ℕ → ℕ → ℚ} {ε : ℚ} {D T : Finset ℕ} {L : List ℕ}

def alternatives (n i : ℕ) (L : List ℕ) :=
  (range (n/i+1)).erase (L.count i)

def replWeight (L : List ℕ) (i y : ℕ) :=
  tiltCount (L.count i) / tiltCount y

theorem repl_pos (L : List ℕ) (i y : ℕ) : 0 < replWeight L i y :=
  div_pos (tilt_pos _) (tilt_pos _)

theorem menu_count_bound (u : OnMenu n L) (x : L.sum = n)
    {i : ℕ} (w : i ∈ Icc 1 n) : L.count i ∈ range (n/i+1) := by
  have y := single_le_sum (f := fun j => L.count j*j) (fun _ _ => Nat.zero_le _) w
  rw [menu_mass u,x] at y
  exact mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le (mem_Icc.mp w).1).mpr y))

theorem envelope_sum (u : OnMenu n L) (x : L.sum = n) :
    (∑ i ∈ Icc 1 n, costEnvelope n i (L.count i)) ≤ 7*n := by
  unfold costEnvelope
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← Nat.cast_sum,menu_mass u,x]
  have a := mul_le_mul_of_nonneg_left (inverse_root_sum n)
    (by positivity : (0:ℝ) ≤ 2*√(n:ℝ))
  have b := mul_le_mul_of_nonneg_left ((inverse_square_sum n).trans
    (sub_le_self _ (by positivity))) (Nat.cast_nonneg (α := ℝ) n)
  nlinarith only [a,b,Real.sq_sqrt (Nat.cast_nonneg n)]

theorem neighbor_sum (u : OnMenu n L) (x : L.sum = n) :
    (∑ i ∈ Icc 1 n, ∑ y ∈ alternatives n i L, replWeight L i y) ≤ 6*n := by
  have g (i) (w : i ∈ Icc 1 n) :
      (∑ y ∈ alternatives n i L, replWeight L i y) ≤ costEnvelope n i (L.count i) - 1 := by
    rw [le_sub_iff_add_le]
    have t := sum_erase_add _ (replWeight L i) (menu_count_bound u x w)
    have k : replWeight L i (L.count i) = 1 := div_self (tilt_pos _).ne'
    rw [k] at t
    exact t.le.trans (tilt_envelope _ _ _ (mem_Icc.mp w).1 (mem_Icc.mp w).2)
  apply (sum_le_sum g).trans
  rw [sum_sub_distrib,sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul]
  linarith [envelope_sum u x]

end
end GraphCounts.BitLayer.OnePass.Cut
