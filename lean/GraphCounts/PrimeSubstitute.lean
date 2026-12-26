import GraphCounts.PrimeSignedScale

/-! Simultaneous substitution. Pick a sparsest vector in an affine
space. Restricting the direction space to its zero coordinates is
injective, since otherwise one more coordinate could be cancelled. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset Decode
open scoped Classical
noncomputable section


variable {I J : Type} [Fintype I] {S : Finset J} {U : I → J → ℚ}

def combineRows (U : I → J → ℚ) (c : I → ℚ) (j : J) := ∑ i, c i * U i j

def IndependentOn (S : Finset J) (U : I → J → ℚ) :=
  ∀ c, (∀ j ∈ S, combineRows U c j = 0) → ∀ i, c i = 0

theorem independent_card (h : IndependentOn S U) : Fintype.card I ≤ S.card := by
  have a : LinearIndependent ℚ (fun i => fun j : ↥S => U i j.val) := by
    rw [Fintype.linearIndependent_iff]
    intro c y
    apply h
    intro j w
    have z := congrFun y ⟨j,w⟩
    simpa only [sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] using z
  simpa [Module.finrank_pi] using a.fintype_card_le_finrank

def survive (S : Finset J) (U : I → J → ℚ) (z : J → ℚ) (c : I → ℚ) :=
  S.filter fun j => z j ≠ combineRows U c j

theorem sparse_substitution (h : IndependentOn S U) (z : J → ℚ) :
    ∃ c, (survive S U z c).card + Fintype.card I ≤ S.card := by
  let V := survive S U z
  have e : ∃ n : ℕ, ∃ c, (V c).card = n := ⟨_,0,rfl⟩
  obtain ⟨c,hc⟩ := Nat.find_spec e
  have low (w : I → ℚ) : (V c).card ≤ (V w).card :=
    hc.le.trans (Nat.find_min' e ⟨w,rfl⟩)
  have sub : V c ⊆ S := filter_subset _ _
  have r : IndependentOn (S \ V c) U := by
    intro b hb
    apply h
    intro j y
    by_contra ne
    let t := (z j - combineRows U c j) / combineRows U b j
    let w := fun i => c i + t*b i
    have eq (k) : combineRows U w k = combineRows U c k + t*combineRows U b k := by
      simp only [combineRows,w,add_mul,sum_add_distrib,mul_sum,mul_assoc]
    have a : j ∈ V c := by
      by_contra l
      exact ne (hb _ (mem_sdiff.mpr ⟨y,l⟩))
    have d : j ∉ V w := by
      intro m
      apply (mem_filter.mp m).2
      rw [eq,show t * _ = _ from div_mul_cancel₀ _ ne]
      ring
    have k : V w ⊂ V c := by
      refine ⟨?_,fun p => d (p a)⟩
      intro i l
      obtain ⟨v,u⟩ := mem_filter.mp l
      by_contra o
      have g := hb i (mem_sdiff.mpr ⟨v,o⟩)
      rw [eq,g,mul_zero,add_zero] at u
      exact o (mem_filter.mpr ⟨v,u⟩)
    exact (not_lt_of_ge (low w)) (card_lt_card k)
  refine ⟨c,?_⟩
  change (V c).card + _ ≤ _
  have := independent_card r
  have := card_sdiff_add_card_eq_card sub
  omega

end
end GraphCounts.BitLayer.OnePass.Cut
