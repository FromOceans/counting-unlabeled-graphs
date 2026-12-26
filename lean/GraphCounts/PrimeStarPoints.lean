import GraphCounts.PrimeLinearStability

/-! The star consists of the all-ones partition and every partition
with just one part of size at least two. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset Decode
open scoped Classical
noncomputable section


variable {n i r : ℕ} {L : List ℕ}

abbrev StarIndex (n : ℕ) := ↥(Icc 2 n)

def hub (n : ℕ) : Nat.Partition n :=
  ⟨(List.replicate n 1 : List ℕ),by
    intro k w
    rw [(List.mem_replicate.mp (Multiset.mem_coe.mp w)).2]; decide,by simp⟩

def spokeList (n i : ℕ) := List.replicate (n-i) 1 ++ [i]

def spoke (i : StarIndex n) : Nat.Partition n :=
  ⟨(spokeList n i.val : List ℕ),by
    intro k w
    have h := mem_Icc.mp i.property
    rcases List.mem_append.mp (Multiset.mem_coe.mp w) with y|y
    · rw [(List.mem_replicate.mp y).2]; decide
    · rw [List.mem_singleton.mp y]; omega,by
    have h := mem_Icc.mp i.property
    simp [spokeList]; omega⟩

theorem spoke_ones (i : StarIndex n) : (spoke i).parts.count 1 = n-i.val := by
  have a : i.val ≠ 1 := by have := mem_Icc.mp i.property; omega
  simp [spoke,spokeList,a]

theorem spoke_inj (n : ℕ) : Function.Injective (@spoke n) := by
  intro i j e
  have g := congrArg (fun p : Nat.Partition n => p.parts.count 1) e
  simp only [spoke_ones] at g
  have hi := mem_Icc.mp i.property
  have hj := mem_Icc.mp j.property
  exact Subtype.ext (by omega)

def rays (n : ℕ) := univ.image (@spoke n)

theorem hub_out (n : ℕ) : hub n ∉ rays n := by
  intro h
  obtain ⟨i,_,e⟩ := mem_image.mp h
  have g := spoke_ones i
  rw [e] at g
  have hi := mem_Icc.mp i.property
  simp [hub] at g
  omega

def starRest (n : ℕ) := (univ : Finset (Nat.Partition n)) \ insert (hub n) (rays n)

abbrev StarTerms (n : ℕ) := StarIndex n ⊕ ↥(starRest n)

theorem star_size (n : ℕ) :
    Fintype.card (StarTerms n) + 1 = Fintype.card (Nat.Partition n) := by
  have b : insert (hub n) (rays n) ⊆ univ := subset_univ _
  have v := card_le_card b
  have z : (insert (hub n) (rays n)).card = Fintype.card (StarIndex n) + 1 := by
    rw [card_insert_of_notMem (hub_out n),rays,card_image_of_injective _ (spoke_inj n),card_univ]
  rw [z,card_univ] at v
  rw [Fintype.card_sum,Fintype.card_coe (starRest n),starRest,card_sdiff_of_subset b,
    z,card_univ]
  omega

def pointMass (L : List ℕ) (p : Nat.Partition n) : ℚ :=
  if p.parts = (L : Histogram) then 1 else 0

theorem masses (u : OnMenu n L) :
    (∑ j : StarIndex n, pointMass L (spoke j)) + pointMass L (hub n) +
    (∑ j : ↥(starRest n), pointMass L j.val) = if n = L.sum then 1 else 0 := by
  have y : (∑ p : Nat.Partition n, pointMass L p) = if n = L.sum then 1 else 0 := by
    by_cases h : n = L.sum
    · let p : Nat.Partition n := ⟨(L : Histogram),fun {i} w => (u i (Multiset.mem_coe.mp w)).1,
        by simpa using h.symm⟩
      rw [if_pos h,Fintype.sum_eq_single p]
      · exact if_pos rfl
      · exact fun q ne => if_neg (fun e => ne (Nat.Partition.ext e))
    · rw [if_neg h]
      apply sum_eq_zero
      intro p _
      apply if_neg
      intro e
      exact h (by simpa [e] using p.parts_sum.symm)
  rw [← y,← sum_sdiff (subset_univ (insert (hub n) (rays n))),sum_insert (hub_out n),
    ← sum_subtype (starRest n) (fun _ => Iff.rfl) (pointMass L)]
  unfold starRest rays
  rw [sum_image (spoke_inj n).injOn]
  ring

end
end GraphCounts.BitLayer.OnePass.Cut
