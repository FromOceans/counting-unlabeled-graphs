import GraphCounts.PrimeSliceRank

/-! Pair at with bt. Take qb copies on the left, qa on the right.
Both sides then use the same weight qabt for each selected letter. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset Decode
open scoped Classical
noncomputable section


structure MatchData (P J : List ℕ) (T : Finset ℕ) (a b W : ℕ) : Prop where
  disj : P.Disjoint J
  left : 0 < a
  right : 0 < b
  sep : a.Coprime b
  atLetter : ∀ i ∈ T, a.Coprime i ∧ b.Coprime i ∧ a*i ∈ P ∧ b*i ∈ J ∧ a*b*i ≤ W

def copies (q a b : ℕ) (R : Histogram) := witness a ((q*b) • R)
def matchedWeight (q a b : ℕ) (R : Histogram) := q*(a*b*R.sum)

variable {P J : List ℕ} {T : Finset ℕ} {a b W q d : ℕ}
    {R U : Histogram}

theorem match_swap (h : MatchData P J T a b W) : MatchData J P T b a W := by
  refine ⟨h.disj.symm,h.right,h.left,h.sep.symm,?_⟩
  intro i hi
  obtain ⟨l,r,s,t,c⟩ := h.atLetter i hi
  rw [mul_comm b a]
  exact ⟨r,l,t,s,c⟩

theorem copy_weight (q a b : ℕ) (R : Histogram) :
    (copies q a b R).sum = matchedWeight q a b R := by
  rw [copies,witness_sum,Multiset.sum_nsmul,smul_eq_mul,matchedWeight]
  ring

theorem letter_mem {z i : ℕ} (x : R ∈ T.powerset.image Finset.val)
    (v : i ∈ (z • R).toList) : i ∈ T := by
  obtain ⟨Y,g,rfl⟩ := mem_image.mp x
  exact mem_powerset.mp g (Multiset.mem_of_mem_nsmul (Multiset.mem_toList.mp v))

theorem copy_support (h : MatchData P J T a b W) (l : GoodLetters T W d)
    (x : R ∈ T.powerset.image Finset.val) (q : ℕ) :
    ∀ i ∈ copies q a b R, 0 < i ∧ i ∈ P := by
  intro i hi
  obtain ⟨t,u,rfl⟩ := List.mem_map.mp hi
  have y := letter_mem x u
  exact ⟨Nat.mul_pos h.left (l t y).1,(h.atLetter t y).2.2.1⟩

theorem matched_bound (h : MatchData P J T a b W)
    (x : R ∈ T.powerset.image Finset.val) : a*b*R.sum ≤ T.card*W := by
  obtain ⟨Y,g,rfl⟩ := mem_image.mp x
  rw [sum_val,mul_sum]
  apply le_trans _ (Nat.mul_le_mul_right W (card_le_card (mem_powerset.mp g)))
  simpa using sum_le_card_nsmul Y (fun i => a*b*id i) W
    (fun i hi => (h.atLetter i (mem_powerset.mp g hi)).2.2.2.2)

theorem copy_cross (h : MatchData P J T a b W) (x : R ∈ T.powerset.image Finset.val)
    (y : U ∈ T.powerset.image Finset.val) (q : ℕ) :
    G (copies q a b R) (copies q b a U) = q^2*(a*b)*G R.toList U.toList := by
  have v : G (copies q a b R) (copies q b a U) =
      G ((q*b) • R).toList ((q*a) • U).toList := by
    unfold copies witness G F
    simp only [List.map_map,Function.comp_def]
    apply congrArg List.sum
    apply List.map_congr_left
    intro i hi
    apply congrArg List.sum
    apply List.map_congr_left
    intro j hj
    have u := (h.atLetter i (letter_mem x hi)).2.1
    have w := (h.atLetter j (letter_mem y hj)).1
    rw [Nat.Coprime.gcd_mul_left_cancel _ (h.sep.mul_right w),
      Nat.Coprime.gcd_mul_left_cancel_right _ u]
  rw [v,copy_left,G_symm,copy_left,G_symm]
  ring

end
end GraphCounts.BitLayer.OnePass.Cut
