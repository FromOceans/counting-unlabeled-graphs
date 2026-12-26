import GraphCounts.PrimeCPBudget

/-! A uniform obstruction independent of the ratio n/u. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset Decode
open scoped Classical
noncomputable section


theorem product_lower :
    ∃ C N : ℕ, 0 < C ∧ ∀ u n : ℕ, N ≤ u → u ≤ n →
      ∀ {s : ℕ} (f : Fin s → ℕ → ℕ → ℚ), ProductApprox n (n^2/u) f → 2^(u.sqrt/C) ≤ s := by
  obtain ⟨K,l,h⟩ := odd_supply
  let W := 90*K
  let C := 12*W
  have w : 0 < W := by unfold W; omega
  have p : 0 < C := by unfold C; omega
  refine ⟨C,((120*K+16)*C)^2,p,?_⟩
  intro u n b v s f rep
  let a := u.sqrt/C
  have y : 120*K+16 ≤ a := (Nat.le_div_iff_mul_le p).mpr (Nat.le_sqrt'.mpr b)
  have z : (6*W*(2*a))^2 ≤ u := by
    apply Nat.le_sqrt'.mp
    rw [show 6*W*(2*a) = C*a by unfold C; ring]
    exact Nat.mul_div_le _ _
  obtain ⟨q,g,t⟩ := replication_budget w (by omega) z v
  obtain ⟨T,j,d⟩ := h (2*a) (by omega)
  have e : 3*q*(T.card*(6*(K*(2*a)))) ≤ n := by
    rw [d]
    apply le_trans _ g
    exact le_of_eq (by unfold W; ring)
  have bound := cp_bound j d.ge e t rep
  rw [d] at bound
  have x := bound.trans (Nat.mul_le_mul_left s (absorb_class (by omega) (by omega)))
  rw [two_mul,pow_add] at x
  exact Nat.le_of_mul_le_mul_right x (by positivity)

end
end GraphCounts.BitLayer.OnePass.Cut
