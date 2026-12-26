import GraphCounts.PrimePhiVolume
import GraphCounts.PrimeTreeSharp

/-! Entries may be arbitrary off the weight-n slice. A weight tag
restores zeros without changing any approximated entry. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset Decode
open scoped Classical
noncomputable section

variable {w n e : ℕ} {s t : Contraction w}

def ApproxPartitions (e n : ℕ) (t : Contraction w) (out : Wire w →ₗ[ℚ] ℚ) :=
  ∀ X : List ℕ, (∀ i ∈ X, 0 < i ∧ i ∈ leaves t) → X.sum = n →
    Near e (tensor n X []) (out (contract t (fun i => X.count i)))

theorem mask_near {P J : List ℕ}
    (A : Matrix ↥(available n P) (Fin w) ℚ)
    (B : Matrix (Fin w) ↥(available n J) ℚ)
    (h : ∀ R T, R.val.sum + T.val.sum = n → Near e (flat n P J R T) ((A*B) R T)) :
    SmallCut e n P J ((n+1)*w) := by
  classical
  let U : Matrix ↥(available n P) (Fin w × Fin (n+1)) ℚ :=
    Matrix.of fun R q => if q.2 = weightTag R then A R q.1 else 0
  let V : Matrix (Fin w × Fin (n+1)) ↥(available n J) ℚ :=
    Matrix.of fun q T => if q.2.val + T.val.sum = n then B q.1 T else 0
  refine ⟨U * V,?_,?_⟩
  · simpa [mul_comm] using (Matrix.rank_mul_le_left U V).trans U.rank_le_card_width
  intro R T
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  simp only [U,V,Matrix.of_apply,ite_mul,zero_mul,Fintype.sum_ite_eq']
  by_cases y : R.val.sum + T.val.sum = n
  · simpa [weightTag,y,Matrix.mul_apply] using h R T y
  · simp [weightTag,y,flat,tensor,Near]

theorem near_subtree (a : Subtree s t) (u : (leaves t).Nodup)
    {out : Wire w →ₗ[ℚ] ℚ} (v : ApproxPartitions e n t out) :
    SmallCut e n (leaves s) (outside s t) ((n+1)*w) := by
  obtain ⟨A,B,f⟩ := subtree_factor n a u out
  apply mask_near A B
  intro R T h
  rw [← f]
  let X := R.val.toList ++ T.val.toList
  have eq : flat n (leaves s) (outside s t) R T = tensor n X [] := by simp [flat,tensor,X]
  rw [eq]
  exact v X (combined_support a R T) (by simpa [X] using h)

end
end GraphCounts.BitLayer.OnePass.Cut
