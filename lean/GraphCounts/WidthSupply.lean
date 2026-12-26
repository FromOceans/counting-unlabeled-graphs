import GraphCounts.LateHeights

/-! At the final downward crossing of width w, no column opens
between two successive closing heights. All interior planes of that
run can be placed at arbitrary consecutive orders. -/
namespace GraphCounts.BitLayer.Compact
open Finset Triangle Taper

theorem opened_le (d i : ℕ) : opened d i ≤ d := (card_filter_le _ _).trans_eq (card_range _)

theorem opened_mono (d : ℕ) : Monotone (opened d) := by
  intro i j e
  unfold opened endAt
  apply card_le_card
  intro k hk
  exact mem_filter.mpr ⟨(mem_filter.mp hk).1,(mem_filter.mp hk).2.trans (top_mono d e)⟩

theorem last_crossing {d w : ℕ} (a : 64 ≤ d) (p : 0 < w) (b : w ≤ d/10) :
    ∃ i, firstLate d ≤ i ∧ i+1 < d ∧ opened d i = i+1+w ∧ opened d (i+1) = i+1+w := by
  let s := (range d).filter (fun i => i+1+w ≤ opened d i)
  have u := initial_width a
  have t := opened_le d (firstLate d)
  have g : firstLate d ∈ s := mem_filter.mpr ⟨mem_range.mpr (by omega),by omega⟩
  let i := s.max' ⟨_,g⟩
  have l : firstLate d ≤ i := le_max' s _ g
  have c : i+1+w ≤ opened d i := (mem_filter.mp (max'_mem s ⟨_,g⟩)).2
  have v := opened_le d i
  have r : i+1 < d := by omega
  have f : opened d (i+1) < i+1+1+w := by
    by_contra! e
    have h : i+1 ≤ i := le_max' s _ (mem_filter.mpr ⟨mem_range.mpr r,e⟩)
    omega
  have q : opened d i ≤ opened d (i+1) := opened_mono d (Nat.le_succ i)
  exact ⟨i,l,r,by omega,by omega⟩

theorem consecutive_edges {i d : ℕ}
    (e : opened d i = opened d (i+1)) :
    ∀ k ∈ edges d, top d i < k → top d (i+1) ≤ k := by
  intro k hk g
  rcases mem_union.mp hk with v|v
  · obtain ⟨j,hj,rfl⟩ := mem_image.mp v
    by_contra! q
    have l : j < opened d (i+1) := (end_iff (zeros_mono _) (mem_range.mp hj)).mpr q.le
    rw [← e] at l
    exact (not_le_of_gt g) ((end_iff (zeros_mono _) (mem_range.mp hj)).mp l)
  · obtain ⟨j,_,rfl⟩ := mem_image.mp v
    exact top_mono _ (show i+1 ≤ j from lt_of_not_ge (fun z => (not_le_of_gt g) (top_mono _ z)))

theorem width_supply {d w : ℕ} (a : 64 ≤ d) (p : 0 < w) (b : w ≤ d/10) :
    ∃ R : Block, Placed R ∧ R.d = d ∧ R.w = w ∧ R.u + d/2 ≤ R.v ∧
      d/2-pad d ≤ R.v-(R.u+pad d) := by
  obtain ⟨i,l,r,f,g⟩ := last_crossing a p b
  have u := late_step l r
  have v := opened_le d i
  have y : top d i < top d (i+1) := by omega
  have t : i+1 = endAt d (top d i) (top d) := by
    have s := (end_iff (top_mono d) (by omega : i < d)).mpr (le_refl (top d i))
    have q : ¬i+1 < endAt d (top d i) (top d) := fun z =>
      (not_le_of_gt y) ((end_iff (top_mono d) r).mp z)
    omega
  let R : Block := ⟨d,i+1,w,top d i,top d (i+1),atHeight d (top d i),
    p,by omega,y,at_ge _ _⟩
  have z : Placed R := ⟨edge_top (show i < d by omega),edge_top r,
    consecutive_edges (f.trans g.symm),t,f.symm,rfl⟩
  exact ⟨R,z,rfl,rfl,u,show d/2-pad d ≤ top d (i+1)-(top d i+pad d) by omega⟩

end GraphCounts.BitLayer.Compact
