import GraphCounts.PrimeFlipCube

/-! Nonnegative products still have exponential cost on the square
root scale at every fixed absolute error below one half. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset Decode
open scoped Classical
noncomputable section


variable {n s : ℕ} {f : Fin s → ℕ → ℕ → ℚ} {ε : ℚ} {D T : Finset ℕ} {L : List ℕ}

theorem cube_positive (h : TestsWithin n ε f) (a : 0 ≤ ε) (p : ε < 1)
    (v : ∀ j i k, 0 ≤ f j i k) (b : D ⊆ Icc 2 n) (r : 0 < n)
    (m : ∑ i ∈ D, i ≤ n) :
    (2*(1-ε))^D.card ≤ (s:ℚ) := by
  have k := sum_le_sum (s := D.powerset) fun T w =>
    cube_prob_large h a p v b r m (mem_powerset.mp w)
  rw [sum_const,card_powerset,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,← mul_pow,
    sum_comm] at k
  apply k.trans
  simpa using sum_le_card_nsmul univ (fun j => ∑ T ∈ D.powerset, cubeProb f D T j) 1
    (fun j _ => cube_prob_sum f D j)

theorem cube_budget (d : ℕ) : 2*(∑ i ∈ Icc 2 (d+1), i) = d*(d+3) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have e : Icc 2 (d+1+1) = insert (d+2) (Icc 2 (d+1)) := by
      ext i
      simp only [mem_Icc,mem_insert]; omega
    rw [e,sum_insert (by simp),mul_add,ih]
    ring

theorem constant_error {d : ℕ} (h : TestsWithin n ε f) (a : 0 ≤ ε) (p : ε < 1)
    (v : ∀ j i k, 0 ≤ f j i k) (r : 0 < n) (w : d*(d+3) ≤ 2*n) :
    (2*(1-ε))^d ≤ (s:ℚ) := by
  have y : d+1 ≤ n := by
    by_cases u : d = 0
    · omega
    · nlinarith [show 1 ≤ d by omega]
  have g := cube_budget d
  have t := cube_positive (D := Icc 2 (d+1)) h a p v (Icc_subset_Icc le_rfl y) r (by omega)
  simpa [Nat.card_Icc] using t

end
end GraphCounts.BitLayer.OnePass.Cut
