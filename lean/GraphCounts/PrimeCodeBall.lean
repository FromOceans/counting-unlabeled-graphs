import GraphCounts.PrimeNearPair

/-! A binary packing estimate from the binomial expansion of 4^m. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset Decode
open scoped Classical
noncomputable section

variable {T : Finset ℕ} {r : ℕ}

def changesAtMost (T : Finset ℕ) (r : ℕ) :=
  T.powerset.filter fun D => D.card ≤ r

theorem ball_weight (T : Finset ℕ) (r : ℕ) :
    (changesAtMost T r).card * 3^(T.card-r) ≤ 4^T.card := by
  have z := prod_add (fun _ : ℕ => (1 : ℕ)) (fun _ => 3) T
  simp only [prod_const,one_pow,one_mul,show (1:ℕ)+3=4 by decide] at z
  rw [z]
  calc
    _ = ∑ _ ∈ changesAtMost T r, 3^(T.card-r) := by simp
    _ ≤ ∑ D ∈ changesAtMost T r, 3^(T \ D).card := by
      apply sum_le_sum
      intro D hD
      obtain ⟨u,v⟩ := mem_filter.mp hD
      rw [card_sdiff_of_subset (mem_powerset.mp u)]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)

theorem ball_bound (h : 5*r ≤ T.card) :
    2^r * (changesAtMost T r).card ≤ 2^T.card := by
  have aux (m : ℕ) (u : 5*r ≤ m) : 2^(r+m) ≤ 3^(m-r) := by
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le u
    rw [show r+(5*r+d) = 6*r+d by omega,show 5*r+d-r=4*r+d by omega,
      pow_add,pow_add,pow_mul,pow_mul]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _) (Nat.pow_le_pow_left (by decide) _)
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 3^(T.card-r) by positivity)
  rw [mul_assoc]
  apply le_trans (Nat.mul_le_mul_left _ (ball_weight T r))
  rw [show (4:ℕ) = 2*2 by decide,mul_pow,← mul_assoc,← pow_add,mul_comm]
  exact Nat.mul_le_mul_left _ (aux _ h)

end
end GraphCounts.BitLayer.OnePass.Cut
