import GraphCounts.PrimeStarLeak

/-! Each two-by-two table is a single nonnegative product. All other
partitions retain a scaled point mass. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset Decode
open scoped Classical
noncomputable section


variable {n i : ℕ} {r : NNRat} {L : List ℕ}

def rayFactor (r : NNRat) (i : StarIndex n) (j k : ℕ) : ℚ :=
  if j = 1 then starError r * spike n k + starMain r * spike (n-i.val) k
  else if j = i.val then starTilt n r * spike 0 k + spike 1 k
  else spike 0 k

def starFactor (n : ℕ) (r : NNRat) (t : StarTerms n) (j k : ℕ) : ℚ :=
  match t with
  | Sum.inl i => rayFactor r i j k
  | Sum.inr p => (if j = 1 then starMain r else 1) * deltaFactor p.val j k

theorem star_nonneg (n : ℕ) (r : NNRat) (t : StarTerms n) (j k : ℕ) :
    0 ≤ starFactor n r t j k := by
  have e : 0 ≤ starError r := by unfold starError; positivity
  have a : 0 ≤ starMain r := by unfold starMain; positivity
  have b : 0 ≤ starTilt n r := by unfold starTilt; positivity
  have y (x : ℕ) : 0 ≤ spike x k := by unfold spike; split <;> norm_num
  cases t with
  | inl i =>
    simp only [starFactor,rayFactor]
    split
    · exact add_nonneg (mul_nonneg e (y _)) (mul_nonneg a (y _))
    split
    · exact add_nonneg (mul_nonneg b (y _)) (y _)
    · exact y _
  | inr p =>
    simp only [starFactor,deltaFactor]
    split_ifs <;> simp [a]

theorem ray_eval (u : OnMenu n L) (r : NNRat) (i : StarIndex n) :
    (∏ j ∈ Icc 1 n, starFactor n r (Sum.inl i) j (L.count j)) =
      starMain r * pointMass L (spoke i) +
      starError r * starTilt n r * pointMass L (hub n) + starLeak L r i := by
  have w := mem_Icc.mp i.property
  have h : 1 ∈ Icc 1 n := mem_Icc.mpr ⟨le_rfl,by omega⟩
  have q : i.val ∈ (Icc 1 n).erase 1 := mem_erase.mpr ⟨by omega,mem_Icc.mpr ⟨by omega,w.2⟩⟩
  have g : (∏ j ∈ ((Icc 1 n).erase 1).erase i.val, starFactor n r (Sum.inl i) j (L.count j)) =
      ∏ j ∈ ((Icc 1 n).erase 1).erase i.val, spike 0 (L.count j) := by
    apply prod_congr rfl
    intro j t
    obtain ⟨m,l⟩ := mem_erase.mp t
    simp [starFactor,rayFactor,m,(mem_erase.mp l).1]
  rw [← mul_prod_erase _ _ h,← mul_prod_erase _ _ q,g,← corner_hub u i,← corner_spoke u i]
  simp only [starFactor,rayFactor,if_neg (show i.val ≠ 1 by omega),if_true,starLeak,corner]
  ring

theorem star_rest_eval (g : 2 ≤ n) (u : OnMenu n L) (r : NNRat) (p : ↥(starRest n)) :
    (∏ j ∈ Icc 1 n, starFactor n r (Sum.inr p) j (L.count j)) =
      starMain r * pointMass L p.val := by
  simp only [starFactor]
  rw [prod_mul_distrib,prod_ite_eq',if_pos (mem_Icc.mpr ⟨le_rfl,by omega⟩),
    delta_product u,pointMass]

end
end GraphCounts.BitLayer.OnePass.Cut
