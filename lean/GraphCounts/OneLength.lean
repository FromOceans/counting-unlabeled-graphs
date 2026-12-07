import GraphCounts.RecoverMark

/-! Semantic endpoint of the single-length reduction. -/
namespace GraphCounts.Mark
noncomputable section
open Finset Decode

def refined (n c : ℕ) (P : Shape → Prop) [DecidablePred P] :=
  ∑ p ∈ (univ : Finset (PermN n)).filter (fun p => cycles p = c ∧ P (shape p).parts), 2^E p

theorem refined_types (n c : ℕ) (P : Shape → Prop) [DecidablePred P] :
    refined n c P = ∑ m ∈ (types n c).filter P, wt m := by
  let s := (univ : Finset (PermN n)).filter (fun p => cycles p = c ∧ P (shape p).parts)
  let t := (univ : Finset (Nat.Partition n)).filter (fun Q => Q.parts.card = c ∧ P Q.parts)
  have hm (p) (hp : p ∈ s) : shape p ∈ t := by
    obtain ⟨he,hp⟩ := (mem_filter.mp hp).2
    exact mem_filter.mpr ⟨mem_univ _,(shape_cycles p).symm.trans he,hp⟩
  have ht : (types n c).filter P = t.image (·.parts) := by
    ext m
    simp only [types,t,mem_filter,mem_image,mem_univ,true_and]
    constructor
    · rintro ⟨⟨Q,hq,rfl⟩,hp⟩
      exact ⟨Q,⟨hq,hp⟩,rfl⟩
    · rintro ⟨Q,⟨hq,hp⟩,rfl⟩
      exact ⟨⟨Q,hq,rfl⟩,hp⟩
  unfold refined
  rw [ht,sum_image (fun _ _ _ _ h => Nat.Partition.ext h),
    ← sum_fiberwise_of_maps_to (g := shape) hm]
  apply sum_congr rfl
  intro Q hQ
  have he : wt Q.parts = typeWeight Q := by simp [wt,number,typeWeight,Q.parts_sum]
  rw [he,← class_weight]
  apply sum_congr _ (fun _ _ => rfl)
  ext p
  simp only [s,classOf,mem_filter,mem_univ,true_and,shape_cycles]
  exact ⟨fun h => h.2,fun h => ⟨by rw [h]; exact (mem_filter.mp hQ).2,h⟩⟩

theorem strip_count (d : ℕ) (m : Shape) : m.count d + (strip d m).card = m.card := by
  have he := congrArg Multiset.card (strip_decomp d m)
  rwa [addBack_card] at he

theorem loss_addBack {R : Shape} {d : ℕ} (hd : 0 < d) (hp : Positive R) (r : ℕ) :
    F d (addBack d r R).toList + loss d R.toList = d*(r + R.card) := by
  have he : F d (addBack d r R).toList = F d (List.replicate r d ++ R.toList) :=
    ((list_addBack d r R).map (Nat.gcd d)).sum_eq
  have hh := loss_eq d R.toList hd (fun x hx => hp x (Multiset.mem_toList.mp hx))
  rw [Multiset.length_toList] at hh
  rw [he,restore,Nat.gcd_self]
  nlinarith only [hh]

theorem contribution_eq {n c d b h : ℕ} (hd : 0 < d) (hb : b ≤ c) (hh : h ≤ d*c) :
    contribution n c d b h =
      refined n c (fun m => m.count d = c-b ∧ F d m.toList = d*c-h) := by
  rw [refined_types]
  let s := (types n c).filter (fun m => (strip d m).card = b)
  let P := fun m : Shape => F d m.toList = d*c-h
  have he : (types n c).filter (fun m => m.count d = c-b ∧ F d m.toList = d*c-h) =
      s.filter P := by
    ext m
    simp only [s,P,mem_filter]
    have ha := strip_count d m
    by_cases hm : m ∈ types n c
    · have hc := (mem_types.mp hm).2.2
      simp only [hm,true_and]
      exact and_congr_left fun _ => by omega
    · simp [hm]
  rw [he,sum_filter]
  have ht := rest_sum (n := n) hd hb (fun m => if P m then wt m else 0)
  change contribution n c d b h = ∑ m ∈ s, if P m then wt m else 0
  rw [ht,contribution,bucket,sum_filter]
  apply sum_congr rfl
  intro R hR
  obtain ⟨hp,_,hc⟩ := mem_types.mp (mem_filter.mp hR).1
  have hu := loss_addBack hd hp (c-b)
  rw [hc,Nat.sub_add_cancel hb] at hu
  have hi : P (addBack d (c-b) R) ↔ loss d R.toList = h := by unfold P; omega
  simp only [hi]

/-- Every valid (multiplicity, gcd sum) cell uses the same finite answer vector. -/
theorem one_length {n c d m f : ℕ} (hd : 0 < d) (hc : c ≤ n) (hm : m ≤ c) (hf : f ≤ d*c)
    (v : (Plan.make n c d).Answers)
    (hv : ∀ j k, v j k = a ((Plan.make n c d).oracleIndex j k)) :
    (Plan.make n c d).fromGraphs v (c-m) (d*c-f) =
      refined n c (fun L => L.count d = m ∧ F d L.toList = f) := by
  have g := Plan.good_make hd hc
  have he := Plan.fromGraphs_correct g v hv (b := c-m) (h := d*c-f)
    (show c-m ≤ c from Nat.sub_le _ _) (show d*c-f ≤ d*c from Nat.sub_le _ _)
  change _ = contribution n c d (c-m) (d*c-f) at he
  rw [he,contribution_eq hd (Nat.sub_le _ _) (Nat.sub_le _ _),
    Nat.sub_sub_self hm,Nat.sub_sub_self hf]

end
end GraphCounts.Mark
