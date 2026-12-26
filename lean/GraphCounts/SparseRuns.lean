import GraphCounts.SparseMoments

namespace GraphCounts.BitLayer.Sparse
open Finset

def starts (A : Finset ℕ) := A.filter fun a => a = 0 ∨ a-1 ∉ A

theorem erase_starts (A : Finset ℕ) (p : ℕ) :
    (starts (A.erase p)).card ≤ (starts A).card + 1 := by
  apply le_trans _ (card_insert_le (p+1) _)
  apply card_le_card
  intro x hx
  obtain ⟨u,h⟩ := mem_filter.mp hx
  by_cases e : x = p+1
  · exact mem_insert.mpr (.inl e)
  apply mem_insert_of_mem
  refine mem_filter.mpr ⟨(mem_erase.mp u).2,?_⟩
  rcases h with z|z
  · exact .inl z
  · by_cases v : x = 0
    · exact .inl v
    exact .inr (fun w => z (mem_erase.mpr ⟨by omega,w⟩))

theorem decompose (A : Finset ℕ) :
    ∃ R : Runs, R.card ≤ (starts A).card ∧ (∑ q ∈ R, q.2) = A.card ∧
      (∀ q ∈ R, 0 < q.2 ∧ Ico q.1 (q.1+q.2) ⊆ A) ∧
      ∀ s ∈ A, ∃ q ∈ R, q.1 ≤ s ∧ s < q.1+q.2 := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases e : A.Nonempty
    · let a := A.min' e
      have ha : a ∈ A := min'_mem _ _
      have first (x : ℕ) (h : x ∈ A) : a ≤ x := min'_le _ _ h
      have ex : ∃ b, a ≤ b ∧ b ∉ A :=
        ⟨A.max' e+1,by have := le_max' _ _ ha; omega,
          fun h => by have := le_max' _ _ h; omega⟩
      let b := Nat.find ex
      have endpt : a ≤ b ∧ b ∉ A := Nat.find_spec ex
      have ab : a < b := lt_of_le_of_ne endpt.1 (fun h => endpt.2 (h ▸ ha))
      have sub : Ico a b ⊆ A := by
        intro x hx
        obtain ⟨l,u⟩ := mem_Ico.mp hx
        exact Classical.byContradiction fun h => Nat.find_min ex u ⟨l,h⟩
      let V := A \ Ico a b
      have v (x : ℕ) (h : x ∈ V) : b < x := by
        obtain ⟨u,g⟩ := mem_sdiff.mp h
        have f := first _ u
        have ne : b ≠ x := fun t => endpt.2 (t.symm ▸ u)
        rw [mem_Ico] at g
        omega
      have vc : V.card + (b-a) = A.card := by
        rw [← Nat.card_Ico]
        exact card_sdiff_add_card_eq_card sub
      have ss : V ⊂ A :=
        ⟨sdiff_subset,fun h => (mem_sdiff.mp (h ha)).2 (mem_Ico.mpr ⟨le_rfl,ab⟩)⟩
      have st : starts V ⊆ (starts A).erase a := by
        intro x hx
        obtain ⟨u,g⟩ := mem_filter.mp hx
        have l := v x u
        refine mem_erase.mpr ⟨by omega,mem_filter.mpr ⟨ss.1 u,.inr ?_⟩⟩
        intro t
        exact (g.resolve_left (by omega)) (mem_sdiff.mpr
          ⟨t,fun h => by have := mem_Ico.mp h; omega⟩)
      have ast : a ∈ starts A := by
        refine mem_filter.mpr ⟨ha,?_⟩
        by_cases h : a = 0
        · exact .inl h
        exact .inr (fun u => by have := first _ u; omega)
      obtain ⟨R,c,n,good,full⟩ := ih V ss
      have ne : (a,b-a) ∉ R := by
        intro h
        have u : a ∈ V := (good _ h).2 (mem_Ico.mpr ⟨le_rfl,by dsimp; omega⟩)
        have := v _ u
        omega
      refine ⟨insert (a,b-a) R,?_,?_,?_,?_⟩
      · have l := c.trans (card_le_card st)
        rw [card_erase_of_mem ast] at l
        have := card_pos.mpr (show (starts A).Nonempty from ⟨_,ast⟩)
        rw [card_insert_of_notMem ne]; omega
      · rw [sum_insert ne,n,add_comm]; exact vc
      · intro q hq
        rcases mem_insert.mp hq with rfl|u
        · dsimp
          rw [Nat.add_sub_of_le ab.le]
          exact ⟨by omega,sub⟩
        · exact ⟨(good _ u).1,(good _ u).2.trans ss.1⟩
      · intro s hs
        by_cases k : s ∈ Ico a b
        · have := mem_Ico.mp k
          exact ⟨_,mem_insert_self _ _,by dsimp; omega⟩
        obtain ⟨q,hq,u⟩ := full s (mem_sdiff.mpr ⟨hs,k⟩)
        exact ⟨q,mem_insert_of_mem hq,u⟩
    · rw [not_nonempty_iff_eq_empty.mp e]
      exact ⟨∅,by simp⟩

end GraphCounts.BitLayer.Sparse
