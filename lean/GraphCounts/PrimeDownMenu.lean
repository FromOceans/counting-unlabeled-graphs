import GraphCounts.PrimeStarDrop

/-! Every other partition is reachable by decreasing at least one
multiplicity. Only n-1 possible decreases need to be tested. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset Decode
open scoped Classical
noncomputable section


variable {n s : ℕ} {f : Fin s → ℕ → ℕ → ℚ} {ε : ℚ} {p q : Nat.Partition n}

def lowerCount (p : Nat.Partition n) (i : ℕ) :=
  if i = 1 then min (p.parts.toList.count i) (n-1) else p.parts.toList.count i

theorem parts_mass (p : Nat.Partition n) :
    ∑ i ∈ Icc 1 n, p.parts.toList.count i * i = n := by
  rw [menu_mass (parts_menu p),Multiset.sum_toList,p.parts_sum]

theorem count_decrease (z : p ≠ q) :
    ∃ i ∈ Icc 1 n, q.parts.toList.count i < p.parts.toList.count i := by
  by_contra! h
  apply z
  apply Nat.Partition.ext
  rw [← Multiset.coe_toList p.parts,← Multiset.coe_toList q.parts]
  apply Multiset.coe_eq_coe.mpr
  apply List.perm_iff_count.mpr
  intro i
  by_cases w : i ∈ Icc 1 n
  · apply le_antisymm (h i w)
    by_contra! b
    have t := sum_lt_sum (s := Icc 1 n)
      (f := fun k => p.parts.toList.count k*k) (g := fun k => q.parts.toList.count k*k)
      (fun k l => Nat.mul_le_mul_right k (h k l))
      ⟨i,w,Nat.mul_lt_mul_of_pos_right b (mem_Icc.mp w).1⟩
    rw [parts_mass,parts_mass] at t
    exact lt_irrefl _ t
  · exact (menu_zero (parts_menu p) w).trans (menu_zero (parts_menu q) w).symm

theorem lower_slot (v : 2 ≤ n) (z : p ≠ q) :
    ∃ i ∈ Icc 1 n, q.parts.toList.count i < lowerCount p i := by
  obtain ⟨i,w,b⟩ := count_decrease z
  refine ⟨i,w,?_⟩
  unfold lowerCount
  split
  next e =>
    subst i
    have y := rest_gap n q.parts.toList
    have a := rest_split (by omega) (parts_menu p)
    have c := rest_split (by omega) (parts_menu q)
    rw [Multiset.sum_toList,p.parts_sum] at a
    rw [Multiset.sum_toList,q.parts_sum] at c
    omega
  next => exact b

theorem lower_budget (p : Nat.Partition n) (v : 2 ≤ n) :
    ∑ i ∈ Icc 1 n, lowerCount p i ≤ n-1 := by
  have l (i) (b : i ∈ Icc 1 n) : lowerCount p i ≤ p.parts.toList.count i*i := by
    apply le_trans _ (Nat.le_mul_of_pos_right _ (mem_Icc.mp b).1)
    unfold lowerCount; split <;> omega
  have y : ∃ i ∈ Icc 1 n, lowerCount p i < p.parts.toList.count i*i := by
    by_cases h : ∃ i ∈ Icc 1 n, i ≠ 1 ∧ 0 < p.parts.toList.count i
    · obtain ⟨i,w,m,a⟩ := h
      have t : 1 < i := by have := mem_Icc.mp w; omega
      refine ⟨i,w,?_⟩
      rw [lowerCount,if_neg m]
      simpa using Nat.mul_lt_mul_of_pos_left t a
    · push_neg at h
      have b : 1 ∈ Icc 1 n := mem_Icc.mpr ⟨le_rfl,by omega⟩
      have y := parts_mass p
      rw [sum_eq_single_of_mem 1 b (fun i w k => by rw [Nat.eq_zero_of_le_zero (h i w k),zero_mul]),
        mul_one] at y
      exact ⟨1,b,by simp [lowerCount,y]; omega⟩
  have z := sum_lt_sum l y
  rw [parts_mass] at z
  omega

end
end GraphCounts.BitLayer.OnePass.Cut
