import GraphCounts.ExtremalWindow

/-! Count the family in the upper certificate by cycle partitions.
All parts are nontrivial, so the number of parts fixes the deficit. -/
namespace GraphCounts.BitLayer.Extremal
noncomputable section
open Finset Decode

def shapes (s k : ℕ) := (univ : Finset (Nat.Partition s)).filter
  (fun P => P.parts.card = k ∧ ∀ x ∈ P.parts, 2 ≤ x)

def mass (s k : ℕ) := ∑ P ∈ shapes s k, (classOf P).card

theorem shape_full {s : ℕ} (p : PermN s) :
    (∀ x ∈ (shape p).parts, 2 ≤ x) ↔ moved p = univ := by
  change (∀ x ∈ p.partition.parts, 2 ≤ x) ↔ _
  rw [Equiv.Perm.parts_partition,Fintype.card_fin,support_is_moved]
  constructor
  · intro h
    by_contra e
    have q : (moved p).card < s := by
      have b := (moved p).card_le_univ
      rw [Fintype.card_fin] at b
      exact lt_of_le_of_ne b (fun i => e ((card_eq_iff_eq_univ _).mp (by rwa [Fintype.card_fin])))
    have a : 1 ∈ Multiset.replicate (s-(moved p).card) 1 :=
      Multiset.mem_replicate.mpr ⟨by omega,rfl⟩
    have := h 1 (Multiset.mem_add.mpr (.inr a))
    omega
  · intro e
    rw [e,card_univ,Fintype.card_fin,Nat.sub_self,Multiset.replicate_zero,add_zero]
    exact fun _ h => Equiv.Perm.two_le_of_mem_cycleType h

theorem member_iff {d k : ℕ} (p : PermN (d+k)) :
    p ∈ family d k ↔ shape p ∈ shapes (d+k) k := by
  simp only [family,stratum,shapes,mem_filter,mem_univ,true_and,shape_full,← shape_cycles]
  have e : cycles p + deficit p = d+k := by
    rw [add_comm]
    exact Nat.sub_add_cancel (cycles_le p)
  have q : deficit p = d ↔ cycles p = k := by omega
  rw [q]

theorem family_eq_mass (d k : ℕ) : (family d k).card = mass (d+k) k := by
  have f (p) (h : p ∈ family d k) := (member_iff p).mp h
  rw [card_eq_sum_ones,mass,← sum_fiberwise_of_maps_to (g := shape) f]
  apply sum_congr rfl
  intro P h
  rw [card_eq_sum_ones]
  apply sum_congr _ (fun _ _ => rfl)
  ext p
  simp only [classOf,mem_filter,member_iff,mem_univ,true_and]
  exact ⟨fun i => i.2,fun i => ⟨by rw [i]; exact h,i⟩⟩

theorem count_mass {s : ℕ} (P : Nat.Partition s)
    (u : ∀ x ∈ P.parts, 2 ≤ x) :
    (∑ j ∈ range (s-1), (j+2)*P.parts.count (j+2)) = s := by
  have aux (L : List ℕ) (h : ∀ x ∈ L, 2 ≤ x) (b : L.sum ≤ s) :
      (∑ j ∈ range (s-1), (j+2)*L.count (j+2)) = L.sum := by
    induction L with
    | nil => simp
    | cons x L ih =>
      obtain ⟨hx,ht⟩ := List.forall_mem_cons.mp h
      rw [List.sum_cons] at b
      have e (j : ℕ) : (x == j+2) = true ↔ x-2 = j := by rw [beq_iff_eq]; omega
      simp only [List.count_cons,e,mul_add,mul_ite,mul_one,mul_zero,sum_add_distrib,
        ih ht (by omega),sum_ite_eq,if_pos (mem_range.mpr (show x-2 < s-1 by omega)),List.sum_cons]
      omega
  have z := aux P.parts.toList (by simpa using u) (by simp [P.parts_sum])
  simpa only [← Multiset.coe_count,Multiset.coe_toList,Multiset.sum_toList,P.parts_sum] using z

end
end GraphCounts.BitLayer.Extremal
