import GraphCounts.PrimePair

namespace GraphCounts.BitLayer.OnePass.Cut
open Finset Decode
open scoped Classical
noncomputable section
variable {n a b : ℕ} {P J : List ℕ} {S : Finset Histogram}

theorem paired_rows (h : Paired n a b P J S) (c : Histogram → ℚ)
    (e : ∀ T ∈ S, (∑ R ∈ S, c R * tensor n (witness a R) (rightList n a b T)) = 0) :
    ∀ U ∈ S, c U = 0 := by
  intro U hu
  let D := S.filter fun R => R.sum = U.sum
  have lim (R : Histogram) (r : R ∈ D) : bounded n R := by
    intro x hx
    have t := (mem_filter.mp r).1
    have u := Multiset.mem_toList.mp hx
    exact ⟨(h.alphabet _ t x u).1,(Multiset.le_sum_of_mem u).trans
      ((Nat.le_mul_of_pos_left _ (Nat.add_pos_left h.left b)).trans (h.budget _ t))⟩
  have k (T : Histogram) (ht : T ∈ D) :
      (∑ R ∈ D, c R * pairRow n a b R * 2^G R.toList T.toList) = 0 := by
    obtain ⟨t,u⟩ := mem_filter.mp ht
    have v : pairCol n a b T ≠ 0 := by
      have := z_list_pos _ (fun i hi => (paired_right h t i hi).1)
      unfold pairCol
      positivity
    apply (mul_eq_zero.mp (show (∑ R ∈ D, c R * pairRow n a b R * 2^G R.toList T.toList) *
        pairCol n a b T = 0 from ?_)).resolve_right v
    rw [← e T t,sum_mul]
    unfold D
    rw [sum_filter]
    apply sum_congr rfl
    intro R r
    rw [paired_entry h r t,u]
    split <;> ring
  have z := gram_rows n D lim (fun R => c R * pairRow n a b R) k U (mem_filter.mpr ⟨hu,rfl⟩)
  apply (mul_eq_zero.mp z).resolve_right
  have := z_list_pos _ (fun i hi => (paired_left h hu i hi).1)
  have := Nat.factorial_pos n
  unfold pairRow
  positivity

theorem paired_rank (h : Paired n a b P J S) : S.card ≤ (flat n P J).rank := by
  classical
  have rows (R : ↥S) : (witness a R.val : Histogram) ∈ available n P := by
    have v := h.budget _ R.property
    rw [add_mul] at v
    apply available_iff.mpr
    rw [Multiset.sum_coe,witness_sum]
    exact ⟨by omega,fun x hx => paired_left h R.property x (Multiset.mem_coe.mp hx)⟩
  have cols (T : ↥S) : (rightList n a b T.val : Histogram) ∈ available n J := by
    have v := paired_weight h T.property
    apply available_iff.mpr
    rw [Multiset.sum_coe]
    exact ⟨by omega,fun x hx => paired_right h T.property x (Multiset.mem_coe.mp hx)⟩
  let l := fun R : ↥S => (⟨_,rows R⟩ : ↥(available n P))
  let j := fun T : ↥S => (⟨_,cols T⟩ : ↥(available n J))
  let M : Matrix ↥S ↥S ℚ := Matrix.of fun R T =>
    tensor n (witness a R.val) (rightList n a b T.val)
  have r : (flat n P J).submatrix l j = M := by
    ext R T
    exact as_list n (witness a R.val) (rightList n a b T.val)
  have z := rank_restrict (flat n P J) l j
  rw [r] at z
  apply le_trans _ z
  rw [← Fintype.card_coe]
  apply ge_of_eq
  apply LinearIndependent.rank_matrix
  rw [Fintype.linearIndependent_iff]
  intro f e R
  let c : Histogram → ℚ := fun i => if g : i ∈ S then f ⟨i,g⟩ else 0
  have u : ∀ T ∈ S, (∑ i ∈ S, c i * tensor n (witness a i) (rightList n a b T)) = 0 := by
    intro T hT
    have v := congrFun e (⟨T,hT⟩ : ↥S)
    rw [← sum_coe_sort]
    simp only [sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,Matrix.row_apply,
      M,Matrix.of_apply] at v
    simpa only [c,dif_pos (Subtype.property _)] using v
  have x := paired_rows h c u R.val R.property
  simpa [c,R.property] using x

end
end GraphCounts.BitLayer.OnePass.Cut
