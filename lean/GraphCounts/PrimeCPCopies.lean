import GraphCounts.PrimeCPBlock

/-! Use even rows and odd columns. Repetition amplifies the
exponent gap quadratically and consumes weight only linearly. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset Decode
open scoped Classical
noncomputable section

open Extremal
variable {n q e r B d : ℕ} {T : Finset ℕ} {S : Finset Histogram}

def GoodLetters (T : Finset ℕ) (B d : ℕ) :=
  ∀ i ∈ T, 0 < i ∧ i ≤ B ∧ Nat.Coprime 2 i ∧ d ≤ i.totient

theorem letter_bound (h : GoodLetters T B d) {R : Histogram}
    (y : R ∈ T.powerset.image Finset.val) : bounded B R ∧ R.sum ≤ T.card*B := by
  obtain ⟨X,g,rfl⟩ := mem_image.mp y
  have t := mem_powerset.mp g
  constructor
  · intro i hi
    have v := h i (t (Multiset.mem_toList.mp hi))
    exact ⟨v.1,v.2.1⟩
  · rw [sum_val]
    apply le_trans _ (Nat.mul_le_mul_right B (card_le_card t))
    simpa using sum_le_card_nsmul X id B (fun i hi => (h i (t hi)).2.1)

theorem copy_paired (h : GoodLetters T B d) (u : S ⊆ T.powerset.image Finset.val)
    (cost : 3*q*(T.card*B) ≤ n) :
    Paired n 2 1 ((T.image (2*·)).toList) (1::T.toList) (S.image (q • ·)) := by
  refine ⟨by decide,by decide,by decide,by simp,?_,?_,?_⟩
  · intro i a b
    obtain ⟨j,_,rfl⟩ := mem_image.mp (mem_toList.mp a)
    rcases List.mem_cons.mp b with t|t
    · omega
    have p := Nat.odd_iff.mp (Nat.coprime_two_left.mp (h _ (mem_toList.mp t)).2.2.1)
    omega
  · intro R y
    obtain ⟨X,x,rfl⟩ := mem_image.mp y
    rw [Multiset.sum_nsmul,smul_eq_mul,← mul_assoc]
    exact (Nat.mul_le_mul_left _ (letter_bound h (u x)).2).trans cost
  · intro R y i hi
    obtain ⟨X,x,rfl⟩ := mem_image.mp y
    obtain ⟨Y,g,rfl⟩ := mem_image.mp (u x)
    have v := mem_powerset.mp g (Multiset.mem_of_mem_nsmul hi)
    exact ⟨(h i v).1,(h i v).2.2.1,by simp,mem_toList.mpr (mem_image_of_mem _ v),
      by simpa using List.mem_cons_of_mem 1 (mem_toList.mpr v)⟩

theorem amplified_distance {A : ℕ} (h : GoodLetters T B d) {R U : Histogram}
    (x : R ∈ T.powerset.image Finset.val) (y : U ∈ T.powerset.image Finset.val)
    (v : r < (symmDiff (paritySet T R) (paritySet T U)).card)
    (gap : 2*r+4*e+1 ≤ A*((r+1)*d)) :
    2*(A*G R.toList U.toList) + (2*r+4*e+1) ≤
      A*G R.toList R.toList + A*G U.toList U.toList := by
  let D := symmDiff (paritySet T R) (paritySet T U)
  have s : D ⊆ T := symmDiff_subset_union.trans (union_subset (filter_subset _ _) (filter_subset _ _))
  have z (i : ℕ) (hi : i ∈ D) : d ≤ i.totient ∧ mult i R.toList ≠ mult i U.toList := by
    refine ⟨(h i (s hi)).2.2.2,?_⟩
    intro a
    have b : i ∈ paritySet T R ↔ i ∈ paritySet T U := by simp only [paritySet,mem_filter,a]
    rcases mem_symmDiff.mp hi with ⟨c,f⟩|⟨c,f⟩
    · exact f (b.mp c)
    · exact f (b.mpr c)
  have b := several_gaps (letter_bound h x).1 (letter_bound h y).1
    (fun i hi => mem_range.mpr (Nat.lt_succ_of_le (h i (s hi)).2.1)) z
  have a := gap.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right d (show r+1 ≤ D.card from v)))
  nlinarith only [a,Nat.mul_le_mul_left A b]

theorem copy_distance (h : GoodLetters T B d) {R U : Histogram}
    (x : R ∈ T.powerset.image Finset.val) (y : U ∈ T.powerset.image Finset.val)
    (v : r < (symmDiff (paritySet T R) (paritySet T U)).card)
    (gap : 2*r+4*e+1 ≤ q^2*((r+1)*d)) :
    2*G (q • R).toList (q • U).toList + (2*r+4*e+1) ≤
      G (q • R).toList (q • R).toList + G (q • U).toList (q • U).toList := by
  simp only [copy_both]
  exact amplified_distance h x y v gap

end
end GraphCounts.BitLayer.OnePass.Cut
