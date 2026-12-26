import GraphCounts.PrimeTensor

namespace GraphCounts.BitLayer.OnePass.Cut
open Finset Decode

variable {n p : ℕ} {R T : Histogram}

theorem z_list_pos (L : List ℕ) (u : ∀ i ∈ L, 0 < i) : 0 < z L := by
  induction L with
  | nil => exact Nat.one_pos
  | cons i L ih =>
    obtain ⟨a,b⟩ := List.forall_mem_cons.mp u
    exact Nat.mul_pos (Nat.mul_pos a (Nat.succ_pos _)) (ih b)

theorem row_nonzero (g : Nat.Prime p) (h : R ∈ smoothBags n p (p+1)) :
    rowScale n p R ≠ 0 := by
  have t : 0 < z (witness p R) := by
    apply z_list_pos
    intro i hi
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
    exact Nat.mul_pos g.pos ((smooth_info h).2 j hj).1
  have := Nat.factorial_pos n
  unfold rowScale
  positivity

theorem col_nonzero (g : Nat.Prime p) (h : R ∈ smoothBags n p (p+1)) :
    colScale n p R ≠ 0 := by
  have t := z_list_pos (column n p R) (fun i hi => (col_info h g i hi).1)
  unfold colScale
  positivity

theorem tensor_entry (g : Nat.Prime p) (h : T ∈ smoothBags n p (p+1)) (R : Histogram) :
    tensor n (witness p R) (column n p T) =
      if R.sum = T.sum then
        rowScale n p R * 2^G R.toList T.toList * colScale n p T
      else 0 := by
  simp only [tensor,separates_weight g h]
  split
  · next e =>
    have y : padding n p T = padding n p R := by rw [padding,padding,e]
    rw [energy_join,cross_padding g h,y,z_append (disjoint_lengths g h R),rowScale,colScale,
      Nat.cast_mul]
    simp only [pow_add,div_eq_mul_inv,mul_inv]
    ring
  · rfl

theorem tensor_rows (g : Nat.Prime p) (n : ℕ) (c : Histogram → ℚ)
    (e : ∀ T ∈ smoothBags n p (p+1),
      (∑ R ∈ smoothBags n p (p+1), c R * tensor n (witness p R) (column n p T)) = 0) :
    ∀ R ∈ smoothBags n p (p+1), c R = 0 := by
  intro U hu
  let S := (smoothBags n p (p+1)).filter fun R => R.sum = U.sum
  have a (R : Histogram) (h : R ∈ S) : bounded n R := by
    have t := (mem_filter.mp h).1
    intro i hi
    have b := witness_budget t
    have l := Multiset.le_sum_of_mem (Multiset.mem_toList.mp hi)
    exact ⟨((smooth_info t).2 i hi).1,by omega⟩
  have k (T : Histogram) (ht : T ∈ S) :
      (∑ R ∈ S, c R * rowScale n p R * 2^G R.toList T.toList) = 0 := by
    obtain ⟨t,u⟩ := mem_filter.mp ht
    have f := e T t
    apply (mul_eq_zero.mp (show (∑ R ∈ S, c R * rowScale n p R * 2^G R.toList T.toList) *
        colScale n p T = 0 from ?_)).resolve_right (col_nonzero g t)
    rw [← f,sum_mul]
    unfold S
    rw [sum_filter]
    apply sum_congr rfl
    intro R _
    rw [tensor_entry g t R,u]
    split <;> ring
  have z := gram_rows n S a (fun R => c R * rowScale n p R) k U (mem_filter.mpr ⟨hu,rfl⟩)
  exact (mul_eq_zero.mp z).resolve_right (row_nonzero g hu)

end GraphCounts.BitLayer.OnePass.Cut
