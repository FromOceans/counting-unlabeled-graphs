import GraphCounts.PrimeResidueSize

/-! A finite construction and cost bound. The Euler product runs
only over lengths retained by the corresponding projection. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset Decode
open scoped Classical
noncomputable section


variable {n q d k : ℕ} {L : List ℕ} {P : Finset ℕ}

def residueEuler (n q : ℕ) (z : ℝ) :=
  ∏ i ∈ (Icc 1 n).filter (fun i => ¬q ∣ i), (1-z^i)⁻¹

theorem residue_bound (n q : ℕ) {z : ℝ} (a : 0 < z) (b : z < 1) :
    ((residueKeys n q).card:ℝ) ≤ residueEuler n q z / z^n := by
  rw [le_div_iff₀ (by positivity)]
  apply (key_finite_bound n q a.le b.le).trans
  rw [residueEuler,prod_filter]
  apply prod_le_prod (fun _ _ => sum_nonneg fun _ _ => by positivity)
  intro i w
  by_cases y : q ∣ i
  · simp [keyChoice,y]
  · rw [if_pos y,keyChoice,if_neg y]
    have t : z^i < 1 := pow_lt_one₀ a.le b (Nat.ne_of_gt (mem_Icc.mp w).1)
    have g (j : ℕ) : z^(j*i) = (z^i)^j := by rw [mul_comm,pow_mul]
    simp only [g]
    rw [← one_div,le_div_iff₀ (by linarith)]
    have e := geom_sum_mul (z^i) (n/i+1)
    linarith [pow_nonneg (pow_nonneg a.le i) (n/i+1)]

theorem residue_saving (v : 0 < n) (y : P.Nonempty)
    (p : ∀ q ∈ P, q.Prime ∧ d ≤ q) (b : n^2 < d^(k+1)) :
    ∃ s : ℕ, (∀ z : ℝ, 0 < z → z < 1 →
      (s:ℝ) ≤ (∑ q ∈ P, residueEuler n q z) / z^n) ∧
      ∃ f : Fin s → ℕ → ℕ → ℚ, (∀ j i r, 0 ≤ f j i r) ∧
        TestsWithin n ((k:ℚ)/P.card) f := by
  obtain ⟨s,e,h⟩ := projection_average v y p b
  refine ⟨s,?_,h⟩
  intro z a t
  rw [e,Nat.cast_sum]
  apply le_trans (sum_le_sum (s := P) (fun q _ => residue_bound n q a t))
  simp only [div_eq_mul_inv,sum_mul,le_refl]

end
end GraphCounts.BitLayer.OnePass.Cut
