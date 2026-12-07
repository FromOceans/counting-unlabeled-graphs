import GraphCounts.Extension

namespace GraphCounts
noncomputable section
open Finset
variable {n : ℕ}

/-- Each transposed edge contributes precisely two points fixed by p² but not p. -/
theorem transposed_points (p : PermN n) :
    (stays (p^2)).card = (stays p).card + 2*(swaps p).card := by
  let T := stays (p^2) \ stays p
  let f := fun x => ({x,p x} : Finset (Fin n))
  have mem (x : Fin n) : x ∈ T ↔ p (p x) = x ∧ p x ≠ x := by
    simp [T,stays,pow_two]
  have maps (x) (hx : x ∈ T) : f x ∈ swaps p := by
    obtain ⟨h1,h2⟩ := (mem x).mp hx
    exact (swap_iff _ _).mpr ⟨x,h2,h1,rfl⟩
  have fiber (t) (ht : t ∈ swaps p) : T.filter (fun x => f x = t) = t := by
    obtain ⟨y,hn,hh,rfl⟩ := (swap_iff _ _).mp ht
    ext x
    rw [mem_filter]
    constructor
    · rintro ⟨_,he⟩
      rw [← he]
      exact mem_insert_self _ _
    · rw [mem_insert,mem_singleton]
      rintro (rfl|rfl)
      · exact ⟨(mem _).mpr ⟨hh,hn⟩,rfl⟩
      · exact ⟨(mem _).mpr ⟨by rw [hh],by rw [hh]; exact hn.symm⟩,
          by simp [f,hh,pair_comm]⟩
  have eq : T.card = 2*(swaps p).card := by
    have h := sum_fiberwise_of_maps_to (g := f) maps (fun _ => (1 : ℕ))
    have he : (∑ t ∈ swaps p, ∑ _x ∈ T.filter (fun x => f x = t), (1 : ℕ)) =
        ∑ _t ∈ swaps p, (2 : ℕ) := by
      apply sum_congr rfl
      intro t ht
      rw [fiber t ht,sum_const,smul_eq_mul,mul_one]
      exact (mem_powersetCard.mp (mem_filter.mp (mem_sdiff.mp ht).1).1).2
    rw [he,sum_const,sum_const,smul_eq_mul,smul_eq_mul,mul_one] at h
    exact h.symm.trans (mul_comm _ _)
  have sub : stays p ⊆ stays (p^2) := by
    intro x hx
    have h := (mem_filter.mp hx).2
    simp [stays,pow_two,h]
  rw [← eq,add_comm]
  exact (card_sdiff_add_card_eq_card sub).symm

theorem stable_identity (p : PermN n) :
    2*(stable p).card + 2*(stays p).card = (stays p).card^2 + (stays (p^2)).card := by
  rw [stable_split,transposed_points]
  nlinarith only [two_choose (stays p).card]

end
end GraphCounts
