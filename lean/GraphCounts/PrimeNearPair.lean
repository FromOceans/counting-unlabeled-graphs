import GraphCounts.PrimeDistortion

/-! Approximate cut matrices and minors of paired lengths. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset Decode
open scoped Classical
noncomputable section

variable {n a b m e k : ℕ} {P J : List ℕ} {S : Finset Histogram}

def SmallCut (e n : ℕ) (P J : List ℕ) (k : ℕ) :=
  ∃ A : Matrix ↥(available n P) ↥(available n J) ℚ,
    A.rank ≤ k ∧ ∀ i j, Near e (flat n P J i j) (A i j)

theorem small_swap (x : SmallCut e n P J k) : SmallCut e n J P k := by
  obtain ⟨A,r,h⟩ := x
  refine ⟨A.transpose,by rwa [Matrix.rank_transpose],?_⟩
  intro R T
  have p : (R.val.toList ++ T.val.toList).Perm (T.val.toList ++ R.val.toList) :=
    List.perm_append_comm
  simpa only [Matrix.transpose_apply,flat,Matrix.of_apply,tensor,p.sum_eq,energy_perm p,z_perm p]
    using h T R

theorem separated_pair (h : Paired n a b P J S) (u : S.card ≤ 2^m)
    (big : ∀ R ∈ S, ∀ T ∈ S, bounded n R → bounded n T → R ≠ T →
      2 * G R.toList T.toList + (2*m+4*e+1) ≤ G R.toList R.toList + G T.toList T.toList)
    (x : SmallCut e n P J k) : S.card ≤ k := by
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
  obtain ⟨A,rank,near⟩ := x
  have lim (R : ↥S) : bounded n R.val := by
    intro i hi
    have v := Multiset.mem_toList.mp hi
    exact ⟨(h.alphabet _ R.property i v).1,(Multiset.le_sum_of_mem v).trans
      ((Nat.le_mul_of_pos_left _ (Nat.add_pos_left h.left b)).trans (h.budget _ R.property))⟩
  have rp (R : ↥S) : 0 < pairRow n a b R.val := by
    have := z_list_pos _ (fun i hi => (paired_left h R.property i hi).1)
    have := Nat.factorial_pos n
    unfold pairRow
    positivity
  have sp (R : ↥S) : 0 < pairCol n a b R.val := by
    have := z_list_pos _ (fun i hi => (paired_right h R.property i hi).1)
    unfold pairCol
    positivity
  have f (R T : ↥S) : flat n P J (l R) (j T) =
      tensor n (witness a R.val) (rightList n a b T.val) :=
    as_list n (witness a R.val) (rightList n a b T.val)
  apply le_trans _ ((rank_restrict A l j).trans rank)
  rw [← Fintype.card_coe]
  apply distorted_rank (m := m) (e := e) _ ((flat n P J).submatrix l j)
    (fun R => pairRow n a b R.val) (fun R => pairCol n a b R.val)
    (fun R T => G R.val.toList T.val.toList) rp sp
  · intro R
    rw [Matrix.submatrix_apply,f,paired_entry h R.property R.property,if_pos rfl]
  · intro R T
    rw [Matrix.submatrix_apply,f,paired_entry h R.property T.property]
    split
    · exact le_rfl
    · exact (mul_pos (mul_pos (rp R) (by positivity)) (sp T)).le
  · simpa using u
  · intro R T ne
    exact big R R.property T T.property (lim R) (lim T) (fun eq => ne (Subtype.ext eq))
  · exact fun R T => near (l R) (j T)

theorem near_pair (h : Paired n a b P J S) (u : S.card ≤ 2^m)
    (big : ∀ R ∈ S, ∀ t ∈ R, 2*m+4*e+1 ≤ t.totient)
    (x : SmallCut e n P J k) : S.card ≤ k := by
  apply separated_pair h u _ x
  intro R r T t p q ne
  exact gram_gap p q ne (fun i v => v.elim (big R r i) (big T t i))

end
end GraphCounts.BitLayer.OnePass.Cut
