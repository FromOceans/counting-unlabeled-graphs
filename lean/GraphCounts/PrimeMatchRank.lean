import GraphCounts.PrimeMatch

/-! A constant number of ones suffices within a fixed weight class. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset Decode
open scoped Classical
noncomputable section

variable {P J : List ℕ} {T : Finset ℕ} {a b W q d n r e w : ℕ}

theorem matched_rank (x : Slice e n P J w) (one : 1 ∈ J)
    (h : MatchData P J T a b W) (l : GoodLetters T W d)
    (cost : 2*q*(T.card*W) ≤ n) (size : 5*r ≤ T.card)
    (gap : 2*r+4*e+1 ≤ q^2*(a*b)*((r+1)*d)) :
    2^r ≤ w*(T.card*W+1) := by
  obtain ⟨S,u,y,v⟩ := parity_pack (fun i hi => (l i hi).1) size
  let I := range (T.card*W+1)
  have c (R : Histogram) (z : R ∈ S) : R.sum ∈ I :=
    mem_range.mpr (Nat.lt_succ_of_le (letter_bound l (u z)).2)
  rw [← y,show T.card*W+1 = I.card from (card_range _).symm]
  apply card_le_mul_card_image_of_maps_to c
  intro t _
  let D := S.filter (fun R => R.sum = t)
  have m (i : ↥D) := mem_filter.mp i.property
  have z (i : ↥D) := u (m i).1
  let pad := n - 2*q*(a*b*t)
  let L := fun i : ↥D => copies q a b i.val
  let K := fun i : ↥D => copies q b a i.val ++ List.replicate pad 1
  let f := fun i : ↥D => pad*(L i).length
  let g := fun i j : ↥D => q^2*(a*b)*G i.val.toList j.val.toList
  change D.card ≤ w
  rw [← Fintype.card_coe]
  apply slice_rank (r := r) x h.disj L K f g
  · exact fun i => copy_support h l (z i) q
  · intro i j hj
    rcases List.mem_append.mp hj with a|a
    · exact copy_support (match_swap h) l (z i) q j a
    · rw [(List.mem_replicate.mp a).2]
      exact ⟨Nat.one_pos,one⟩
  · intro i j
    have t' := matched_bound h (z i)
    rw [(m i).2] at t'
    have fit := (Nat.mul_le_mul_left (2*q) t').trans cost
    unfold L K
    rw [List.sum_append,copy_weight,copy_weight,List.sum_replicate_nat,mul_one,
      matchedWeight,matchedWeight,(m i).2,(m j).2,mul_comm b a,← add_assoc,
      show q*(a*b*t)+q*(a*b*t)=2*q*(a*b*t) by ring]
    exact Nat.add_sub_of_le fit
  · intro i j
    unfold K
    rw [G_symm,G_append,G_symm (copies q b a j.val)]
    apply congrArg₂ Nat.add (copy_cross h (z i) (z j) q)
    have ff : Nat.gcd 1 = fun _ => 1 := by funext j; simp
    simp [G,F,f,ff]
  · rw [Fintype.card_coe,← y]
    exact card_le_card (filter_subset _ _)
  · intro i j ne
    exact amplified_distance l (z i) (z j)
      (v _ (m i).1 _ (m j).1 (fun a => ne (Subtype.ext a))) gap

theorem match_either (x : Slice e n P J w) (one : 1 ∈ P ++ J)
    (h : MatchData P J T a b W) (l : GoodLetters T W d)
    (cost : 2*q*(T.card*W) ≤ n) (size : 5*r ≤ T.card)
    (gap : 2*r+4*e+1 ≤ q^2*(a*b)*((r+1)*d)) :
    2^r ≤ w*(T.card*W+1) := by
  rcases List.mem_append.mp one with y|y
  · rw [mul_comm a b] at gap
    exact matched_rank (slice_swap x) y (match_swap h) l cost size gap
  · exact matched_rank x y h l cost size gap

end
end GraphCounts.BitLayer.OnePass.Cut
