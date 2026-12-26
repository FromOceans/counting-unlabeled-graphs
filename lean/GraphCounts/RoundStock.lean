import GraphCounts.GapPacking

/-! Interpret the abstract charges in a packing as disjoint subsets
of actual movable rows, retaining enough unused rows of each width. -/
namespace GraphCounts.BitLayer.Compact
open Finset Taper

theorem Packs.bound {d x : ℕ} {jobs : List (ℕ × ℕ)} {f : ℕ → ℕ} (p : Packs d x jobs f) :
    plenty d f := by
  induction p with
  | done _ _ h => exact h
  | step g _ _ ih => exact fun w => (Nat.le_add_right _ (g w)).trans (ih w)

variable {α : Type} [DecidableEq α]

theorem take_rows {s : Finset α} {n : ℕ} (a : n ≤ s.card) :
    ∃ t ⊆ s, t.card = n := by
  refine ⟨(s.toList.take n).toFinset,?_,?_⟩
  · intro x hx
    exact mem_toList.mp (List.mem_of_mem_take (List.mem_toFinset.mp hx))
  · rw [List.toFinset_card_of_nodup (nodup_toList s).take,List.length_take,
      length_toList,min_eq_left a]

def Stock (d : ℕ) (width : α → ℕ) (s : Finset α) (f : ℕ → ℕ) :=
  ∀ w ∈ Icc 1 (d/10), d/2-pad d ≤ f w + (s.filter (fun i => width i = w)).card

theorem withdraw {d : ℕ} {width : α → ℕ} {s : Finset α} {f g : ℕ → ℕ}
    (b : Stock d width s f) (a : plenty d (f+g)) :
    ∃ t ⊆ s, (∑ i ∈ t, width i) = span d g ∧ Stock d width (s \ t) (f+g) := by
  let W := Icc 1 (d/10)
  let row := fun w => s.filter (fun i => width i = w)
  have avail (w : ℕ) : ∃ t ⊆ row w, t.card = if w ∈ W then g w else 0 := by
    apply take_rows
    split
    · rename_i h
      have := b w h
      have u : f w+g w ≤ _ := a w
      unfold row
      omega
    · exact Nat.zero_le _
  choose T sub size using avail
  have same {i : α} {w : ℕ} (h : i ∈ T w) := (mem_filter.mp (sub w h)).2
  have dis : (W : Set ℕ).PairwiseDisjoint T := by
    apply pairwiseDisjoint_iff.mpr
    rintro i _ j _ ⟨x,hx⟩
    exact (same (mem_inter.mp hx).1).symm.trans (same (mem_inter.mp hx).2)
  let t := W.biUnion T
  have inc : t ⊆ s := biUnion_subset.mpr fun w _ => (sub w).trans (filter_subset _ _)
  refine ⟨t,inc,?_,?_⟩
  · unfold t
    rw [sum_biUnion dis,span]
    apply sum_congr rfl
    intro w hw
    rw [sum_eq_card_nsmul (fun _ h => same h),size,if_pos hw,smul_eq_mul,mul_comm]
  · intro w hw
    have e : (s \ t).filter (fun i => width i = w) = row w \ T w := by
      ext i
      simp only [row,mem_filter,mem_sdiff]
      constructor
      · rintro ⟨⟨u,n⟩,z⟩
        exact ⟨⟨u,z⟩,fun v => n (mem_biUnion.mpr ⟨w,hw,v⟩)⟩
      · rintro ⟨⟨u,z⟩,n⟩
        refine ⟨⟨u,?_⟩,z⟩
        intro v
        obtain ⟨k,_,r⟩ := mem_biUnion.mp v
        exact n ((show k = w from (same r).symm.trans z) ▸ r)
    rw [e,Pi.add_apply]
    have v := card_sdiff_add_card_eq_card (sub w)
    rw [size,if_pos hw] at v
    have l : d/2-pad d ≤ f w + (row w).card := b w hw
    omega

end GraphCounts.BitLayer.Compact
