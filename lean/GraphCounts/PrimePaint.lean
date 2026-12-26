import GraphCounts.PrimePalette

/-! Average over all paintings. In the retained family, no red
prime can appear in a blue slot or in any grey residual. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset
open scoped Classical

variable {α : Type} [DecidableEq α] [Fintype α] {q : ℕ}

theorem paint_subset (h : 2 ≤ q) (a b : α) (D : Finset α) :
    favorable q a b D ⊆ colorings α q := by
  intro f hf
  apply Fintype.mem_piFinset.mpr
  intro i
  have hi := Fintype.mem_piFinset.mp hf i
  unfold palette at hi
  split at hi
  · rw [mem_singleton.mp hi]; exact mem_range.mpr (by omega)
  split at hi
  · rw [mem_singleton.mp hi]; exact mem_range.mpr h
  split at hi
  · exact mem_range.mpr (mem_Ico.mp hi).2
  · exact hi

theorem paint_values {a b : α} {D : Finset α} {f : α → ℕ}
    (x : a ≠ b) (y : a ∉ D) (z : b ∉ D) (e : f ∈ favorable q a b D) :
    f a = 0 ∧ f b = 1 ∧ ∀ i ∈ D, 2 ≤ f i := by
  have v := Fintype.mem_piFinset.mp e
  refine ⟨by simpa [palette] using v a,by simpa [palette,x.symm] using v b,?_⟩
  intro i hi
  have l : i ≠ a := fun t => y (t ▸ hi)
  have r : i ≠ b := fun t => z (t ▸ hi)
  have s := v i
  simp only [palette,if_neg l,if_neg r,if_pos hi] at s
  exact (mem_Ico.mp s).1

theorem paint_select (T : Finset ℕ) (a b : ℕ → α) (D : ℕ → Finset α)
    (h : 2 ≤ q) (e : ∀ t ∈ T, a t ≠ b t ∧ a t ∉ D t ∧ b t ∉ D t ∧ 4*(D t).card ≤ q) :
    ∃ U ⊆ T, T.card ≤ 2*q*q*U.card ∧
      ∀ t ∈ U, ∀ u ∈ U, a t ≠ b u ∧ a t ∉ D u ∧ b t ∉ D u := by
  classical
  let C := colorings α q
  let F := fun t => favorable q (a t) (b t) (D t)
  let pick := fun f => T.filter fun t => f ∈ F t
  have p : C.Nonempty := by
    refine ⟨fun _ => 0,Fintype.mem_piFinset.mpr ?_⟩
    exact fun _ => mem_range.mpr (by omega)
  obtain ⟨f,_,best⟩ := exists_max_image C (fun g => (pick g).card) p
  have eq : (∑ t ∈ T, (F t).card) = ∑ g ∈ C, (pick g).card := by
    have r (t : ℕ) : (F t).card = (C.filter fun g => g ∈ F t).card := by
      have sub : F t ⊆ C := paint_subset h _ _ _
      congr 1
      ext i
      exact ⟨fun u => mem_filter.mpr ⟨sub u,u⟩,fun u => (mem_filter.mp u).2⟩
    simp only [r,pick,card_filter]
    rw [sum_comm]
  refine ⟨pick f,filter_subset _ _,?_,?_⟩
  · have l : (∑ _ ∈ T, C.card) ≤ ∑ t ∈ T, 2*q*q*(F t).card := by
      apply sum_le_sum
      intro t ht
      obtain ⟨x,y,z,c⟩ := e t ht
      exact (color_fraction x y z h c).trans_eq (by unfold F; ring)
    rw [sum_const,nsmul_eq_mul,Nat.cast_id,← mul_sum,eq] at l
    have v := sum_le_card_nsmul C _ (pick f).card best
    rw [nsmul_eq_mul,Nat.cast_id] at v
    apply Nat.le_of_mul_le_mul_right _ (card_pos.mpr p)
    exact l.trans ((Nat.mul_le_mul_left _ v).trans_eq (by ring))
  · have v (t : ℕ) (ht : t ∈ pick f) :
        f (a t) = 0 ∧ f (b t) = 1 ∧ ∀ i ∈ D t, 2 ≤ f i := by
      obtain ⟨g,r⟩ := mem_filter.mp ht
      obtain ⟨x,y,z,_⟩ := e t g
      exact paint_values x y z r
    intro t ht u hu
    obtain ⟨x,y,_⟩ := v t ht
    obtain ⟨_,z,c⟩ := v u hu
    refine ⟨fun r => ?_,fun r => ?_,fun r => ?_⟩
    · rw [r] at x; omega
    · have := c _ r; omega
    · have := c _ r; omega

end GraphCounts.BitLayer.OnePass.Cut
