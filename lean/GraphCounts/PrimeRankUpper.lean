import GraphCounts.PrimeResidual
import GraphCounts.PrimeSandwich

/-! Factor each flattening through the cache slice at that suffix. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset
open scoped Classical
noncomputable section

def sliceKeys (n m : ℕ) (J : List ℕ) :=
  (evaluate n m).2.keys.toFinset.filter fun q => q.1 = J

theorem rank_slice (n m : ℕ) (P J : List ℕ) (e : OnePass.order n = P ++ J)
    (j : J ≠ []) : (flat n P J).rank ≤ (sliceKeys n m J).card := by
  classical
  have key (R : ↥(available n P)) : (J,state n J R.val.toList) ∈ sliceKeys n m J := by
    obtain ⟨b,u⟩ := available_iff.mp R.property
    refine mem_filter.mpr ⟨List.mem_toFinset.mpr (Std.HashMap.mem_keys.mpr
      (all_keys n m P J _ e ?_ ?_ j)),rfl⟩
    · exact fun x hx => (u x (Multiset.mem_toList.mp hx)).2
    · rwa [Multiset.sum_toList]
  let k := fun R : ↥(available n P) => (⟨_,key R⟩ : ↥(sliceKeys n m J))
  let A : Matrix ↥(available n P) ↥(sliceKeys n m J) ℚ :=
    Matrix.of fun R q => if q = k R then price n R.val.toList else 0
  let B : Matrix ↥(sliceKeys n m J) ↥(available n J) ℚ :=
    Matrix.of fun q T => residual q.val T.val.toList
  have a : flat n P J = A * B := by
    ext R T
    rw [Matrix.mul_apply]
    simp only [A,B,flat,Matrix.of_apply,ite_mul,zero_mul,sum_ite_eq',mem_univ,if_true]
    obtain ⟨b,u⟩ := available_iff.mp R.property
    have v := (available_iff.mp T.property).2
    exact tensor_split e (by rwa [Multiset.sum_toList])
      (fun _ h => (u _ (Multiset.mem_toList.mp h)).2)
      (fun _ h => (v _ (Multiset.mem_toList.mp h)).2)
  rw [a,← Fintype.card_coe]
  exact (Matrix.rank_mul_le_left A B).trans A.rank_le_card_width

theorem cut_rank_upper (n m : ℕ) (P J : List ℕ) (e : OnePass.order n = P ++ J) :
    (flat n P J).rank ≤ (evaluate n m).2.size := by
  by_cases j : J = []
  · subst J
    have z : ∀ R ∈ available n [], R = 0 := by
      intro R h
      exact Multiset.eq_zero_of_forall_notMem fun x hx =>
        List.not_mem_nil (((available_iff.mp h).2 x hx).2)
    have t : (available n []).card ≤ 1 :=
      card_le_one.mpr fun R h T g => (z R h).trans (z T g).symm
    have v := (principal_pos n).trans_le (principal_lower n m)
    apply (flat n P []).rank_le_card_width.trans
    rw [Fintype.card_coe]
    exact t.trans (Nat.pos_of_mul_pos_left v)
  · apply (rank_slice n m P J e j).trans
    rw [← Std.HashMap.length_keys,← List.toFinset_card_of_nodup Std.HashMap.nodup_keys]
    exact card_filter_le _ _

end
end GraphCounts.BitLayer.OnePass.Cut
