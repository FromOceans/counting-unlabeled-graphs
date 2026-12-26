import GraphCounts.PrimeStarPoints

/-! The four corners use only the multiplicities at one and i.
The two off-diagonal corners have weights n-i and n+i. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset Decode
open scoped Classical
noncomputable section


variable {n i r : ℕ} {L : List ℕ}

def spike (a k : ℕ) : ℚ := if a = k then 1 else 0

def corner (L : List ℕ) (i : StarIndex n) (a b : ℕ) :=
  spike a (L.count 1) * spike b (L.count i.val) *
    ∏ j ∈ ((Icc 1 n).erase 1).erase i.val, spike 0 (L.count j)

theorem corner_cases (L : List ℕ) (i : StarIndex n) (a b : ℕ) :
    corner L i a b = 0 ∨ corner L i a b = 1 := by
  by_cases u : ∃ j ∈ ((Icc 1 n).erase 1).erase i.val, L.count j ≠ 0
  · obtain ⟨j,w,k⟩ := u
    left
    unfold corner
    rw [prod_eq_zero w (show spike 0 (L.count j) = 0 from if_neg k.symm),mul_zero]
  · push_neg at u
    unfold corner
    rw [prod_eq_one (fun j w => show spike 0 (L.count j) = 1 from if_pos (u j w).symm)]
    unfold spike
    split_ifs <;> norm_num

theorem corner_weight (u : OnMenu n L) (i : StarIndex n) {a b : ℕ}
    (h : corner L i a b ≠ 0) : L.sum = a + b*i.val := by
  have w := mem_Icc.mp i.property
  have p : 1 ∈ Icc 1 n := mem_Icc.mpr ⟨le_rfl,by omega⟩
  have q : i.val ∈ (Icc 1 n).erase 1 := mem_erase.mpr ⟨by omega,mem_Icc.mpr ⟨by omega,w.2⟩⟩
  have x : a = L.count 1 := by by_contra e; simp [corner,spike,e] at h
  have y : b = L.count i.val := by by_contra e; simp [corner,spike,e] at h
  have z (j) (t : j ∈ ((Icc 1 n).erase 1).erase i.val) : L.count j*j = 0 := by
    by_cases e : 0 = L.count j
    · rw [← e,zero_mul]
    · unfold corner at h
      rw [prod_eq_zero t (show spike 0 (L.count j) = 0 from if_neg e),mul_zero] at h
      contradiction
  rw [← menu_mass u,← add_sum_erase _ _ p,← add_sum_erase _ _ q,sum_eq_zero z,x,y,
    add_zero,mul_one]

theorem corner_point (u : OnMenu n L) (i : StarIndex n) (p : Nat.Partition n)
    (a b : ℕ) (x : p.parts.count 1 = a) (y : p.parts.count i.val = b)
    (z : ∀ j, j ≠ 1 → j ≠ i.val → p.parts.count j = 0) :
    corner L i a b = pointMass L p := by
  have w := mem_Icc.mp i.property
  have h : 1 ∈ Icc 1 n := mem_Icc.mpr ⟨le_rfl,by omega⟩
  have q : i.val ∈ (Icc 1 n).erase 1 := mem_erase.mpr ⟨by omega,mem_Icc.mpr ⟨by omega,w.2⟩⟩
  rw [pointMass,← delta_product u p,← mul_prod_erase _ _ h,← mul_prod_erase _ _ q,
    ← mul_assoc,corner]
  have r (j) : deltaFactor p j (L.count j) = spike (p.parts.count j) (L.count j) := by
    have e : p.parts.toList.count j = p.parts.count j := by
      simpa only [Multiset.coe_count] using congrArg (Multiset.count j) (Multiset.coe_toList p.parts)
    simp [deltaFactor,spike,e]
  rw [r,r,x,y]
  congr 1
  apply prod_congr rfl
  intro j t
  obtain ⟨m,l⟩ := mem_erase.mp t
  rw [r,z j (mem_erase.mp l).1 m]

theorem corner_hub (u : OnMenu n L) (i : StarIndex n) :
    corner L i n 0 = pointMass L (hub n) := by
  have a : i.val ≠ 1 := by have := mem_Icc.mp i.property; omega
  apply corner_point u
  · simp [hub]
  · simp [hub,List.count_replicate,Ne.symm a]
  · intro j z _; simp [hub,List.count_replicate,Ne.symm z]

theorem corner_spoke (u : OnMenu n L) (i : StarIndex n) :
    corner L i (n-i.val) 1 = pointMass L (spoke i) := by
  have a : i.val ≠ 1 := by have := mem_Icc.mp i.property; omega
  apply corner_point u _ _ _ _ (spoke_ones i)
  · simp [spoke,spokeList,List.count_replicate,Ne.symm a]
  · intro j z w; simp [spoke,spokeList,List.count_replicate,Ne.symm z,Ne.symm w]

end
end GraphCounts.BitLayer.OnePass.Cut
