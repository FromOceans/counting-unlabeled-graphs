import GraphCounts.PrimeStarTerms

/-! One fewer nonnegative term suffices at inverse square root error.
The formula is rational even when n-1 is not a square. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset Decode
open scoped Classical
noncomputable section


variable {n i : ℕ} {r : NNRat} {L : List ℕ}

theorem star_hub_total (g : 2 ≤ n) (r : NNRat) :
    (Fintype.card (StarIndex n):ℚ) * (starError r * starTilt n r) = starMain r := by
  have y : Fintype.card (StarIndex n) = n-1 := by
    rw [Fintype.card_coe,Nat.card_Icc]; omega
  have t : 0 < ((n-1:ℕ):ℚ) := by exact_mod_cast (show 0 < n-1 by omega)
  rw [y,starTilt,starMain]
  field_simp

theorem star_sum (g : 2 ≤ n) (u : OnMenu n L) (r : NNRat) :
    (∑ t : StarTerms n, ∏ j ∈ Icc 1 n, starFactor n r t j (L.count j)) =
    starMain r * (if n = L.sum then 1 else 0) +
      ∑ i : StarIndex n, starLeak L r i := by
  rw [Fintype.sum_sum_type]
  simp only [ray_eval u,star_rest_eval g u,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,
    ← mul_sum]
  rw [← mul_assoc (Fintype.card (StarIndex n):ℚ),star_hub_total g,← masses u]
  ring

theorem star_factor_test (g : 2 ≤ n) (b : (r:ℚ)*r ≤ ((n-1:ℕ):ℚ)) :
    TestsWithin n (starError r)
      (fun j => starFactor n r ((Fintype.equivFin (StarTerms n)).symm j)) := by
  let E := (Fintype.equivFin (StarTerms n)).symm
  intro L u
  let G := fun t => ∏ j ∈ Icc 1 n, starFactor n r t j (L.count j)
  change |(∑ j, G (E j)) - _| ≤ _
  rw [Equiv.sum_comp E G]
  unfold G
  rw [star_sum g u,abs_le]
  have t : starMain r + starError r = 1 := by
    unfold starMain starError
    field_simp
  have e := star_leak_total u g b
  split <;> constructor <;> linarith [e.1,e.2]

theorem star_drop {r : ℕ} (g : 2 ≤ n) (b : r*r ≤ n-1) :
    ∃ s, s+1 = Fintype.card (Nat.Partition n) ∧
      ∃ f : Fin s → ℕ → ℕ → ℚ, (∀ j i k, 0 ≤ f j i k) ∧ TestsWithin n (starError r) f := by
  let E := (Fintype.equivFin (StarTerms n)).symm
  refine ⟨_,star_size n,fun j => starFactor n r (E j),fun _ _ _ => star_nonneg _ _ _ _ _,?_⟩
  exact star_factor_test g (r := (r : NNRat)) (by simpa only [NNRat.coe_natCast] using (show (r:ℚ)*r ≤ ((n-1:ℕ):ℚ) by exact_mod_cast b))

theorem positive_drop (g : 2 ≤ n) :
    ∃ s, s+1 = Fintype.card (Nat.Partition n) ∧
      ∃ f : Fin s → ℕ → ℕ → ℚ, (∀ j i k, 0 ≤ f j i k) ∧
        TestsWithin n (1 / (((n-1).sqrt:ℚ)+1)) f :=
  by simpa only [starError,NNRat.coe_natCast] using star_drop g (Nat.sqrt_le (n-1))

end
end GraphCounts.BitLayer.OnePass.Cut
