import GraphCounts.Cycles

namespace GraphCounts
noncomputable section
open Finset
variable {n : ℕ}

/-- A canonical bijection between a finite vertex subset and an initial segment. -/
def enumSet (s : Finset (Fin n)) (k : ℕ) (h : s.card = k) : Fin k ≃ ↥s :=
  (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact h)).symm

theorem support_count (n i : ℕ) (hn : 0 < n) : (stratum n i).card ≤ n^(2*i) := by
  let k := min n (2*i)
  let A := ↥(stratum n i)
  have pad (p : A) : ∃ s : Finset (Fin n), moved p.val ⊆ s ∧ s.card = k := by
    have hs := support_le p.val
    rw [(mem_filter.mp p.property).2] at hs
    have hu := (moved p.val).card_le_univ
    rw [Fintype.card_fin] at hu
    obtain ⟨s,hs,_,hk⟩ := exists_subsuperset_card_eq (subset_univ (moved p.val))
      (le_min hu hs) (by simp)
    exact ⟨s,hs,hk⟩
  choose S hS hcard using pad
  let e := fun p : A => enumSet (S p) k (hcard p)
  let code := fun p : A => fun j : Fin k => p.val ((e p) j).val
  have outside (p : A) (x : Fin n) (hx : x ∉ S p) : p.val x = x := by
    by_contra hne
    exact hx (hS p (by simp [moved,hne]))
  have member (p : A) (x : Fin n) : x ∈ S p ↔ ∃ j, code p j = x := by
    constructor
    · intro hx
      have hm : p.val.symm x ∈ S p := by
        by_contra h
        have hh := outside p _ h
        rw [Equiv.apply_symm_apply] at hh
        exact h (hh ▸ hx)
      obtain ⟨j,hj⟩ := (e p).surjective ⟨_,hm⟩
      refine ⟨j, ?_⟩
      unfold code
      rw [hj]
      exact p.val.apply_symm_apply _
    · rintro ⟨j,rfl⟩
      by_contra h
      have he := p.val.injective (outside p _ h)
      apply h
      unfold code
      rw [he]
      exact ((e p) j).property
  have hinj : Function.Injective code := by
    intro p q he
    have hset : S p = S q := by ext x; rw [member, member, he]
    apply Subtype.ext
    apply Equiv.ext
    intro x
    by_cases hx : x ∈ S p
    · obtain ⟨j,hj⟩ := (e p).surjective ⟨x,hx⟩
      have hall : ∀ j, ((e p) j).val = ((e q) j).val := by
        unfold e
        generalize hcard p = hp
        generalize hcard q = hq
        revert hp
        rw [hset]
        intro hp j
        rfl
      have hpoint := congrFun he j
      change p.val ((e p) j).val = q.val ((e q) j).val at hpoint
      rw [← hall j, hj] at hpoint
      exact hpoint
    · rw [outside p _ hx, outside q _ (hset ▸ hx)]
  have bound := Nat.card_le_card_of_injective code hinj
  change Nat.card ↥(stratum n i) ≤ Nat.card (Fin k → Fin n) at bound
  rw [Nat.card_fun, Nat.card_eq_fintype_card, Fintype.card_coe,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin, Fintype.card_fin] at bound
  exact bound.trans (Nat.pow_le_pow_right hn (min_le_right _ _))

end
end GraphCounts
