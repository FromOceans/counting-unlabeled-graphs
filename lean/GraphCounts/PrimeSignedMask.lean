import GraphCounts.PrimeWeightFilter

/-! Products of two separated sums can be flattened through the
Cartesian product of their index sets. This enforces exact support. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset Decode
open scoped Classical
noncomputable section


variable {s t n e : ℕ}

def pairProducts (f : Fin s → ℕ → ℕ → ℚ) (g : Fin t → ℕ → ℕ → ℚ)
    (k : Fin (s*t)) (i a : ℕ) :=
  let q : Fin s × Fin t := finProdFinEquiv.symm k
  f q.1 i a * g q.2 i a

theorem pair_value (f : Fin s → ℕ → ℕ → ℚ) (g : Fin t → ℕ → ℕ → ℚ)
    (n : ℕ) (L : List ℕ) :
    productValue (pairProducts f g) n L = productValue f n L * productValue g n L := by
  let F := fun q : Fin s × Fin t => ∏ i ∈ Icc 1 n, f q.1 i (L.count i) * g q.2 i (L.count i)
  change (∑ k, F (finProdFinEquiv.symm k)) = _
  rw [Equiv.sum_comp _ F,Fintype.sum_prod_type]
  simp only [F,prod_mul_distrib,productValue,sum_mul,mul_sum]
  rw [sum_comm]

theorem impose_product_mask (a : 0 < n) {f : Fin s → ℕ → ℕ → ℚ}
    (h : ProductApprox n e f) : MaskedProducts n e (pairProducts f (weightFactor n)) := by
  intro L p
  rw [pair_value,weight_test a p]
  by_cases b : L.sum = n
  · rw [if_pos b.symm,mul_one]
    exact h L (fun i w => (p i w).1) b
  · simp [b,Ne.symm b,tensor,Near]

theorem masked_signed_upper :
    ∃ B N : ℕ, ∀ u n : ℕ, N ≤ u → u ≤ n →
      ∃ s ≤ 2^(B*u.sqrt)*(n^2+1), ∃ f : Fin s → ℕ → ℕ → ℚ, MaskedProducts n (n^2/u) f := by
  obtain ⟨_,B,N,_,p⟩ := product_width
  refine ⟨B,N+1,?_⟩
  intro u n h z
  obtain ⟨s,l,f,_,r⟩ := (p u n (by omega) z).1
  exact ⟨_,Nat.mul_le_mul_right _ l,_,impose_product_mask (by omega) r⟩

end
end GraphCounts.BitLayer.OnePass.Cut
