import GraphCounts.PrimeCPScale
import GraphCounts.PrimeErrorScale

/-! A cut matrix with no constraints at weights other than n.
Passing to a legal rectangle avoids a factor n+1. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset Decode
open scoped Classical
noncomputable section


def Slice (e n : ℕ) (P J : List ℕ) (w : ℕ) :=
  ∃ A : Matrix ↥(available n P) ↥(available n J) ℚ,
    A.rank ≤ w ∧ ∀ i j, i.val.sum + j.val.sum = n → Near e (flat n P J i j) (A i j)

variable {w n e : ℕ} {P J : List ℕ} {s t : Contraction w}

theorem slice_swap (x : Slice e n P J w) : Slice e n J P w := by
  obtain ⟨A,r,h⟩ := x
  refine ⟨A.transpose,by rwa [Matrix.rank_transpose],?_⟩
  intro R T v
  have p : (R.val.toList ++ T.val.toList).Perm (T.val.toList ++ R.val.toList) :=
    List.perm_append_comm
  simpa only [Matrix.transpose_apply,flat,Matrix.of_apply,tensor,p.sum_eq,energy_perm p,z_perm p]
    using h T R (by rwa [add_comm])

theorem slice_tree (a : Subtree s t) (u : (leaves t).Nodup)
    {out : Wire w →ₗ[ℚ] ℚ} (v : ApproxPartitions e n t out) :
    Slice e n (leaves s) (outside s t) w := by
  obtain ⟨A,B,f⟩ := subtree_factor n a u out
  refine ⟨A*B,by simpa using (Matrix.rank_mul_le_left A B).trans A.rank_le_card_width,?_⟩
  intro R T h
  rw [← f]
  let X := R.val.toList ++ T.val.toList
  have eq : flat n (leaves s) (outside s t) R T = tensor n X [] := by simp [flat,tensor,X]
  rw [eq]
  exact v X (combined_support a R T) (by simpa [X] using h)

theorem slice_minor {ι : Type} [Fintype ι] (x : Slice e n P J w) (L K : ι → List ℕ)
    (l : ∀ i, ∀ y ∈ L i, 0 < y ∧ y ∈ P)
    (k : ∀ i, ∀ y ∈ K i, 0 < y ∧ y ∈ J) (sum : ∀ i j, (L i).sum + (K j).sum = n) :
    ∃ A : Matrix ι ι ℚ, A.rank ≤ w ∧ ∀ i j, Near e (tensor n (L i) (K j)) (A i j) := by
  obtain ⟨A,b,h⟩ := x
  have rows (i) : (L i : Histogram) ∈ available n P := by
    refine available_iff.mpr ⟨?_,fun y hy => l i y (Multiset.mem_coe.mp hy)⟩
    rw [Multiset.sum_coe]; have := sum i i; omega
  have cols (j) : (K j : Histogram) ∈ available n J := by
    refine available_iff.mpr ⟨?_,fun y hy => k j y (Multiset.mem_coe.mp hy)⟩
    rw [Multiset.sum_coe]; have := sum j j; omega
  let f := fun i => (⟨_,rows i⟩ : ↥(available n P))
  let g := fun i => (⟨_,cols i⟩ : ↥(available n J))
  refine ⟨A.submatrix f g,(rank_restrict A f g).trans b,?_⟩
  intro i j
  have t : flat n P J (f i) (g j) = tensor n (L i) (K j) := as_list n (L i) (K j)
  rw [← t]
  exact h _ _ (by simpa [f,g] using sum i j)

end
end GraphCounts.BitLayer.OnePass.Cut
