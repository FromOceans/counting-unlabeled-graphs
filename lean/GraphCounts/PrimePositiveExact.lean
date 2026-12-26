import GraphCounts.PrimePositiveMask

/-! Exact nonnegative product complexity with prescribed support. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset Decode
open scoped Classical
noncomputable section


variable {n s e : ℕ} {L : List ℕ} {f : Fin s → ℕ → ℕ → ℚ}

theorem parts_menu (p : Nat.Partition n) : OnMenu n p.parts.toList :=
  menu_of_sum (fun _ h => p.parts_pos (Multiset.mem_toList.mp h))
    (by rw [Multiset.sum_toList,p.parts_sum])

theorem positive_lower (r : MaskedProducts n e f) (v : ∀ j i c, 0 ≤ f j i c) :
    Fintype.card (Nat.Partition n) ≤ s := by
  choose g h using fun p : Nat.Partition n =>
    live_exists r v (parts_menu p) (by rw [Multiset.sum_toList,p.parts_sum])
  have inj : Function.Injective g := by
    intro p q a
    have b := h p
    rw [a] at b
    have y : p.parts.toList.Perm q.parts.toList :=
      List.perm_iff_count.mpr fun i => le_antisymm
        (live_le r v (parts_menu q) (parts_menu p) (h q) b i)
        (live_le r v (parts_menu p) (parts_menu q) b (h q) i)
    exact Nat.Partition.ext (by simpa using Multiset.coe_eq_coe.mpr y)
  simpa using Fintype.card_le_of_injective g inj

def pointFactor (p : Nat.Partition n) (i k : ℕ) : ℚ :=
  (if i = 1 then tensor n p.parts.toList [] else 1) *
    (if p.parts.toList.count i = k then 1 else 0)

theorem point_nonneg (p : Nat.Partition n) (i k : ℕ) : 0 ≤ pointFactor p i k := by
  unfold pointFactor tensor
  split_ifs <;> positivity

theorem point_product (a : 0 < n) (b : OnMenu n L) (p : Nat.Partition n) :
    ∏ i ∈ Icc 1 n, pointFactor p i (L.count i) =
      if p.parts = (L : Histogram) then tensor n L [] else 0 := by
  rw [show (∏ i ∈ Icc 1 n, pointFactor p i (L.count i)) =
    ∏ i ∈ Icc 1 n, ((if i = 1 then tensor n p.parts.toList [] else 1) *
      (if p.parts.toList.count i = L.count i then 1 else 0)) from rfl,
    prod_mul_distrib,prod_ite_eq',if_pos (mem_Icc.mpr ⟨le_rfl,a⟩)]
  by_cases h : p.parts = (L : Histogram)
  · have y : p.parts.toList.Perm L := Multiset.coe_eq_coe.mp (by rw [Multiset.coe_toList,h])
    simp only [if_pos h,y.count_eq,if_true,prod_const_one,mul_one,tensor,List.append_nil,
      y.sum_eq,energy_perm y,z_perm y]
  · rw [if_neg h]
    have d : ∃ i ∈ Icc 1 n, p.parts.toList.count i ≠ L.count i := by
      by_contra! y
      apply h
      rw [← Multiset.coe_toList p.parts]
      apply Multiset.coe_eq_coe.mpr
      apply List.perm_iff_count.mpr
      intro i
      by_cases z : i ∈ Icc 1 n
      · exact y i z
      · exact (menu_zero (parts_menu p) z).trans (menu_zero b z).symm
    obtain ⟨i,u,v⟩ := d
    exact mul_eq_zero_of_right _ (prod_eq_zero u (if_neg v))

theorem positive_exact (a : 0 < n) :
    ∃ f : Fin (Fintype.card (Nat.Partition n)) → ℕ → ℕ → ℚ,
      (∀ j i c, 0 ≤ f j i c) ∧ ∀ L : List ℕ, OnMenu n L → productValue f n L = tensor n L [] := by
  let E := (Fintype.equivFin (Nat.Partition n)).symm
  refine ⟨fun j => pointFactor (E j),fun _ => point_nonneg _,?_⟩
  intro L b
  let G := fun p : Nat.Partition n => ∏ i ∈ Icc 1 n, pointFactor p i (L.count i)
  change ∑ j, G (E j) = _
  rw [Equiv.sum_comp E G]
  by_cases y : L.sum = n
  · let p : Nat.Partition n := ⟨(L : Histogram),fun {i} h => (b i (Multiset.mem_coe.mp h)).1,
      by simpa using y⟩
    rw [Fintype.sum_eq_single p]
    · exact (point_product a b p).trans (if_pos rfl)
    · intro q ne
      exact (point_product a b q).trans (if_neg (fun e => ne (Nat.Partition.ext e)))
  · have z (p : Nat.Partition n) : p.parts ≠ (L : Histogram) := by
      intro h
      apply y
      simpa [h] using p.parts_sum
    simp [G,point_product a b,z,tensor,y]

end
end GraphCounts.BitLayer.OnePass.Cut
