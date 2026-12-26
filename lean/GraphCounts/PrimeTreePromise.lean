import GraphCounts.PrimeTreeRank

/-! Require correctness only on partitions of exactly n.
A tag for the left weight restores the missing zero entries. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset
open scoped Classical
noncomputable section

variable {w n : ℕ} {s t : Contraction w}

def OnPartitions (n : ℕ) (t : Contraction w) (out : Wire w →ₗ[ℚ] ℚ) :=
  ∀ X : List ℕ, (∀ i ∈ X, 0 < i ∧ i ∈ leaves t) → X.sum = n →
    out (contract t (fun i => X.count i)) = tensor n X []

def weightTag {P : List ℕ} (R : ↥(available n P)) : Fin (n+1) :=
  ⟨R.val.sum,Nat.lt_succ_of_le (available_iff.mp R.property).1⟩

theorem restore_zeros {P J : List ℕ}
    (A : Matrix ↥(available n P) (Fin w) ℚ)
    (B : Matrix (Fin w) ↥(available n J) ℚ)
    (h : ∀ R T, R.val.sum + T.val.sum = n → (flat n P J) R T = (A*B) R T) :
    (flat n P J).rank ≤ (n+1)*w := by
  classical
  let U : Matrix ↥(available n P) (Fin w × Fin (n+1)) ℚ :=
    Matrix.of fun R q => if q.2 = weightTag R then A R q.1 else 0
  let V : Matrix (Fin w × Fin (n+1)) ↥(available n J) ℚ :=
    Matrix.of fun q T => if q.2.val + T.val.sum = n then B q.1 T else 0
  have f : flat n P J = U * V := by
    ext R T
    rw [Matrix.mul_apply,Fintype.sum_prod_type]
    simp only [U,V,Matrix.of_apply,ite_mul,zero_mul,Fintype.sum_ite_eq']
    by_cases y : R.val.sum + T.val.sum = n
    · rw [h R T y,Matrix.mul_apply]
      simp [weightTag,y]
    · simp [weightTag,y,flat,tensor]
  rw [f]
  simpa [mul_comm] using (Matrix.rank_mul_le_left U V).trans U.rank_le_card_width

theorem promised_rank (a : Subtree s t) (u : (leaves t).Nodup)
    {out : Wire w →ₗ[ℚ] ℚ} (v : OnPartitions n t out) :
    (flat n (leaves s) (outside s t)).rank ≤ (n+1)*w := by
  obtain ⟨A,B,f⟩ := subtree_factor n a u out
  apply restore_zeros A B
  intro R T h
  rw [← f]
  let X := R.val.toList ++ T.val.toList
  have e : tensor n R.val.toList T.val.toList = tensor n X [] := by simp [tensor,X]
  exact e.trans (v X (combined_support a R T) (by simpa [X] using h)).symm

end
end GraphCounts.BitLayer.OnePass.Cut
