import GraphCounts.PrimePeel

/-! Avoid all previously eliminated coordinates. Each available
pair with difference 2^i encodes one bit. Different bits within the
same group are allowed to use the same length. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset Decode
open scoped Classical
noncomputable section


variable {r n : ℕ} {E : Finset ℕ}

theorem fresh_pair (E : Finset ℕ) (d : ℕ) :
    ∃ x, 2 ≤ x ∧ x ≤ 2*E.card+2 ∧ x ∉ E ∧ x+d ∉ E := by
  let F := E ∪ E.image (fun i => i-d)
  have h : F.card ≤ 2*E.card := (card_union_le _ _).trans
    (by rw [two_mul]; exact Nat.add_le_add_left card_image_le _)
  have a : ¬ Icc 2 (2*E.card+2) ⊆ F := by
    intro z
    have := card_le_card z
    rw [Nat.card_Icc] at this
    omega
  obtain ⟨x,w,y⟩ := not_subset.mp a
  obtain ⟨b,c⟩ := mem_Icc.mp w
  refine ⟨x,b,c,fun v => y (mem_union.mpr (.inl v)),fun v => y (mem_union.mpr (.inr ?_))⟩
  exact mem_image.mpr ⟨x+d,v,Nat.add_sub_cancel x d⟩

theorem fresh_range (E : Finset ℕ) (r : ℕ) :
    ∃ (D : Finset ℕ) (a : ℕ), D.card ≤ 2*r ∧ r ≤ a ∧ a ≤ r*(2*E.card+2) ∧
      (∀ i ∈ D, i ∉ E ∧ 2 ≤ i ∧ i ≤ a+2^r) ∧
      ∀ j < 2^r, ∃ L : List ℕ, (∀ i ∈ L, i ∈ D) ∧ L.sum = a+j := by
  induction r with
  | zero =>
    refine ⟨∅,0,by simp,by simp,by simp,by simp,?_⟩
    intro j hj
    rw [pow_zero] at hj
    exact ⟨[],by simp,by simp; omega⟩
  | succ r ih =>
    obtain ⟨D,a,c,h,y,l,u⟩ := ih
    obtain ⟨x,b,v,p,q⟩ := fresh_pair E (2^r)
    let A := insert x (insert (x+2^r) D)
    have sub : D ⊆ A := fun i hi => mem_insert_of_mem (mem_insert_of_mem hi)
    refine ⟨A,a+x,?_,by omega,?_,?_,?_⟩
    · exact (card_insert_le _ _).trans
        (by have := card_insert_le (x+2^r) D; omega)
    · rw [Nat.succ_mul]; omega
    · intro i w
      rw [pow_succ]
      simp only [A,mem_insert] at w
      rcases w with rfl|rfl|z
      · exact ⟨p,b,by omega⟩
      · exact ⟨q,b.trans (Nat.le_add_right _ _),by omega⟩
      · obtain ⟨j,k,t⟩ := l _ z
        exact ⟨j,k,by omega⟩
    · intro j hj
      rw [pow_succ] at hj
      by_cases o : j < 2^r
      · obtain ⟨L,m,k⟩ := u j o
        refine ⟨x::L,List.forall_mem_cons.mpr
          ⟨mem_insert_self _ _,fun i w => sub (m i w)⟩,?_⟩
        rw [List.sum_cons,k]; omega
      · obtain ⟨L,m,k⟩ := u (j-2^r) (by omega)
        refine ⟨(x+2^r)::L,List.forall_mem_cons.mpr
          ⟨mem_insert_of_mem (mem_insert_self _ _),fun i w => sub (m i w)⟩,?_⟩
        rw [List.sum_cons,k]; omega

theorem fresh_block (v : 0 < r) (b : r*(2*E.card+2)+2^r ≤ n) :
    ∃ D ⊆ Icc 1 n \ E, 1 ∉ D ∧ D.card ≤ 2*r ∧ Nonempty (WeightBlock n (2^r) D) := by
  obtain ⟨D,a,c,h,y,l,u⟩ := fresh_range E r
  choose X p f using fun j : Fin (2^r) => u j.val j.isLt
  refine ⟨D,?_,?_,c,⟨⟨X,p,?_,?_,?_⟩⟩⟩
  · intro i w
    obtain ⟨k,m,t⟩ := l i w
    exact mem_sdiff.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,k⟩
  · intro e
    have := (l 1 e).2.1
    omega
  · intro j; rw [f]; omega
  · intro j; rw [f]; omega
  · intro i j ij
    simp only [f]
    exact Nat.add_lt_add_left ij a

end
end GraphCounts.BitLayer.OnePass.Cut
