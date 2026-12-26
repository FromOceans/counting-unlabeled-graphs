import GraphCounts.PrimeMissingOwner

/-! Match the obstruction for terms contributing at least one minus
the error somewhere on the legal slice. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset Decode
open scoped Classical
noncomputable section


variable {n i : ℕ} {r : NNRat} {L : List ℕ}

theorem star_peak (v : 2 ≤ n) (r : NNRat) (t : StarTerms n) :
    ∃ p : Nat.Partition n, 1-starError r ≤
      ∏ j ∈ Icc 1 n, starFactor n r t j (p.parts.toList.count j) := by
  have eq : 1-starError r = starMain r := by
    unfold starMain starError
    field_simp; ring
  have own (p : Nat.Partition n) : pointMass p.parts.toList p = 1 := by
    simp [pointMass]
  cases t with
  | inl i =>
    refine ⟨spoke i,?_⟩
    rw [ray_eval (parts_menu _),own,eq,mul_one]
    have g : 0 ≤ pointMass (spoke i).parts.toList (hub n) := by
      unfold pointMass; split <;> norm_num
    have y (a b : ℕ) : 0 ≤ corner (spoke i).parts.toList i a b := by
      rcases corner_cases (spoke i).parts.toList i a b with z|z <;> rw [z]; norm_num
    have w : 0 ≤ starError r := by unfold starError; positivity
    have m : 0 ≤ starMain r := by unfold starMain; positivity
    have b : 0 ≤ starTilt n r := by unfold starTilt; positivity
    apply le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity))
    exact add_nonneg (mul_nonneg w (y _ _)) (mul_nonneg (mul_nonneg m b) (y _ _))
  | inr p =>
    refine ⟨p.val,?_⟩
    rw [star_rest_eval v (parts_menu _),own,mul_one,eq]

theorem anchored_upper (v : 2 ≤ n) (b : (r:ℚ)*r ≤ ((n-1:ℕ):ℚ)) :
    ∃ s, s+1 = Fintype.card (Nat.Partition n) ∧
      ∃ f : Fin s → ℕ → ℕ → ℚ, (∀ j i k, 0 ≤ f j i k) ∧ TestsWithin n (starError r) f ∧
        ∀ j, ∃ p : Nat.Partition n, 1-starError r ≤ termAt f p j := by
  let E := (Fintype.equivFin (StarTerms n)).symm
  refine ⟨_,star_size n,fun j => starFactor n r (E j),fun _ _ _ => star_nonneg _ _ _ _ _,
    star_factor_test v b,fun j => star_peak v r (E j)⟩

theorem anchored_threshold (v : 2 ≤ n) (r : NNRat) :
    (∃ s, s < Fintype.card (Nat.Partition n) ∧
      ∃ f : Fin s → ℕ → ℕ → ℚ, (∀ j i k, 0 ≤ f j i k) ∧ TestsWithin n (starError r) f ∧
        ∀ j, ∃ p : Nat.Partition n, 1-starError r ≤ termAt f p j) ↔ (r:ℚ)*r ≤ ((n-1:ℕ):ℚ) := by
  constructor
  · rintro ⟨s,k,f,b,h,y⟩
    have a : 0 < starError r := by unfold starError; positivity
    have t : starError r ≤ 1 := by
      rw [starError,div_le_iff₀ (by positivity)]; simp
    have w := anchored_sharp h a.le v b k t y
    have e : 1-starError r = r*starError r := by
      unfold starError
      field_simp; ring
    rw [e,mul_pow] at w
    have c := le_of_mul_le_mul_right w (by positivity)
    rw [sq] at c
    exact c
  · intro l
    obtain ⟨s,k,m⟩ := anchored_upper v l
    exact ⟨s,by omega,m⟩

theorem anchored_iff (v : 2 ≤ n) {ε : ℚ} (h : 0 < ε) (t : ε ≤ 1) :
    (∃ s, s < Fintype.card (Nat.Partition n) ∧
      ∃ f : Fin s → ℕ → ℕ → ℚ, (∀ j i k, 0 ≤ f j i k) ∧ TestsWithin n ε f ∧
        ∀ j, ∃ p : Nat.Partition n, 1-ε ≤ termAt f p j) ↔
    (1-ε)^2 ≤ ((n-1:ℕ):ℚ)*ε^2 := by
  constructor
  · rintro ⟨s,k,f,b,l,y⟩
    exact anchored_sharp l h.le v b k t y
  · intro y
    let r : NNRat := ⟨(1-ε)/ε,div_nonneg (sub_nonneg.mpr t) h.le⟩
    have e : starError r = ε := by
      change 1/((1-ε)/ε+1) = ε
      field_simp; ring
    have w : (r:ℚ)*r ≤ ((n-1:ℕ):ℚ) := by
      change (1-ε)/ε*((1-ε)/ε) ≤ _
      rw [← sq,div_pow,div_le_iff₀ (by positivity)]
      exact y
    simpa only [e] using (anchored_threshold v r).mpr w

end
end GraphCounts.BitLayer.OnePass.Cut
