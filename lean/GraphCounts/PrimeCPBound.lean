import GraphCounts.PrimeCPCopies

/-! Group by the weight before repetition. The factor in the
rank estimate is independent of the replication count. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset Decode
open scoped Classical
noncomputable section


theorem cp_bound {n s B d r e q : ℕ} {T : Finset ℕ} {f : Fin s → ℕ → ℕ → ℚ}
    (h : GoodLetters T B d) (size : 5*r ≤ T.card) (cost : 3*q*(T.card*B) ≤ n)
    (gap : 2*r+4*e+1 ≤ q^2*((r+1)*d)) (rep : ProductApprox n e f) :
    2^r ≤ s*(T.card*B+1) := by
  obtain ⟨S,u,y,v⟩ := parity_pack (fun i hi => (h i hi).1) size
  have p := copy_paired h u cost
  let I := range (T.card*B+1)
  have b (R : Histogram) (x : R ∈ S) : R.sum ∈ I :=
    mem_range.mpr (Nat.lt_succ_of_le (letter_bound h (u x)).2)
  rw [← y,show T.card*B+1 = I.card from (card_range _).symm]
  apply card_le_mul_card_image_of_maps_to b
  intro t _
  let D := S.filter (fun R => R.sum = t)
  have m (i : ↥D) := mem_filter.mp i.property
  change D.card ≤ s
  rw [← Fintype.card_coe]
  apply cp_block (r := r) rep p (fun i : ↥D => q • i.val)
  · intro i
    exact mem_image.mpr ⟨i.val,(m i).1,rfl⟩
  · intro i j
    rw [Multiset.sum_nsmul,Multiset.sum_nsmul,(m i).2,(m j).2]
  · rw [Fintype.card_coe,← y]
    exact card_le_card (filter_subset _ _)
  · intro i j ne
    exact copy_distance h (u (m i).1) (u (m j).1)
      (v _ (m i).1 _ (m j).1 (fun a => ne (Subtype.ext a))) gap

end
end GraphCounts.BitLayer.OnePass.Cut
