import GraphCounts.PrimeAffineSum

/-! Each tangent gives a product of rational functions of individual
cycle multiplicities, with one scalar coefficient. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset Decode
open scoped Classical
noncomputable section

open Extremal
variable {n q e b : ℕ} {L : List ℕ}

def leafSlope (q : ℕ) (p : Point n) (j : ℕ) :=
  ∑ i, (i.val+1).totient * ((q*p i)*mark (i.val+1) j)

theorem dot_counts (q : ℕ) (p : Point n) (h : ∀ j ∈ L, 0 < j ∧ j ≤ n) :
    tiltDot q p (profileList n L) = ∑ j ∈ Icc 1 n, L.count j * leafSlope q p j := by
  have s : L.toFinset ⊆ Icc 1 n := fun j hj => mem_Icc.mpr (h j (List.mem_toFinset.mp hj))
  unfold tiltDot profileList
  simp only [mult_support _ _ s,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [leafSlope,mul_sum]
  apply sum_congr rfl
  intro i _
  ring

theorem central_counts (h : ∀ j ∈ L, 0 < j ∧ j ≤ n) :
    z L = ∏ j ∈ Icc 1 n, j^L.count j * (L.count j).factorial := by
  rw [z_product,prod_list_count,← prod_mul_distrib]
  apply prod_subset (fun j hj => mem_Icc.mpr (h j (List.mem_toFinset.mp hj)))
  intro j _ hj
  rw [List.count_eq_zero_of_not_mem (fun v => hj (List.mem_toFinset.mpr v))]
  simp

def productLeaf (q : ℕ) (p : Point n) (j c : ℕ) : ℚ :=
  2^(c*leafSlope q p j) / (↑(j^c*c.factorial) : ℚ)

def productCoeff (q : ℕ) (p : Point n) : ℚ :=
  n.factorial / 2^(tangentCost q p/2)

def productTable (n q : ℕ) (m : ℕ → ℕ) : ℚ :=
  ∑ p ∈ phiBall n (n/q), productCoeff q p * ∏ j ∈ Icc 1 n, productLeaf q p j (m j)

theorem product_factor (q : ℕ) (h : ∀ j ∈ L, 0 < j ∧ j ≤ n) :
    productTable n q (fun i => L.count i) =
      (n.factorial / (z L : ℚ)) * tangentSum q (profileList n L) := by
  rw [productTable,tangentSum,mul_sum]
  apply sum_congr rfl
  intro p _
  unfold productCoeff productLeaf tangentTerm
  rw [prod_div_distrib,prod_pow_eq_pow_sum,← Nat.cast_prod,← central_counts h,dot_counts q p h]
  ring

theorem product_approx (a : 0 < q) (h : ∀ i ∈ L, 0 < i ∧ i ≤ n) (y : L.sum = n)
    (size : (phiBall n (n/q)).card ≤ 2^b)
    (lo : q*n/2 ≤ e) (hi : b+(n+1)/2 ≤ e) :
    Near e (tensor n L []) (productTable n q (fun i => L.count i)) := by
  rw [product_factor q h]
  have v : tensor n L [] = (n.factorial / (z L : ℚ)) * 2^energy L := by
    simp only [tensor,List.append_nil,y,if_true]
    ring
  rw [v]
  exact near_scale (tangent_near a h y size lo hi) (by positivity)

end
end GraphCounts.BitLayer.OnePass.Cut
