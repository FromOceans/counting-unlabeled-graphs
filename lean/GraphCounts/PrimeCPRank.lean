import GraphCounts.PrimeCodeMinor

/-! A sum of s products has rank at most s on every rectangular
set of inputs. Factors may be signed. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset Decode
open scoped Classical
noncomputable section


def productValue {s : ℕ} (f : Fin s → ℕ → ℕ → ℚ) (n : ℕ) (L : List ℕ) :=
  ∑ j, ∏ i ∈ Icc 1 n, f j i (L.count i)

def ProductApprox {s : ℕ} (n e : ℕ) (f : Fin s → ℕ → ℕ → ℚ) :=
  ∀ L : List ℕ, (∀ i ∈ L, 0 < i) → L.sum = n → Near e (tensor n L []) (productValue f n L)

variable {s n e : ℕ} {f : Fin s → ℕ → ℕ → ℚ}
variable {ι κ : Type} [Fintype κ]

def productMinor (f : Fin s → ℕ → ℕ → ℚ) (n : ℕ) (L : ι → List ℕ) (K : κ → List ℕ) :
    Matrix ι κ ℚ := Matrix.of fun i j => productValue f n (L i ++ K j)

theorem product_minor_rank (f : Fin s → ℕ → ℕ → ℚ) (n : ℕ) (L : ι → List ℕ) (K : κ → List ℕ)
    (P J : List ℕ) (d : P.Disjoint J) (l : ∀ i, ∀ x ∈ L i, x ∈ P)
    (k : ∀ i, ∀ x ∈ K i, x ∈ J) : (productMinor f n L K).rank ≤ s := by
  let A : Matrix ι (Fin s) ℚ := Matrix.of fun i j =>
    ∏ x ∈ Icc 1 n, if x ∈ P then f j x ((L i).count x) else 1
  let B : Matrix (Fin s) κ ℚ := Matrix.of fun j i =>
    ∏ x ∈ Icc 1 n, if x ∈ P then 1 else f j x ((K i).count x)
  have a : productMinor f n L K = A*B := by
    ext i j
    rw [Matrix.mul_apply,productMinor,Matrix.of_apply,productValue]
    apply sum_congr rfl
    intro r _
    simp only [A,B,Matrix.of_apply,← prod_mul_distrib]
    apply prod_congr rfl
    intro x _
    rw [List.count_append]
    by_cases p : x ∈ P
    · have y : x ∉ K j := fun v => d p (k _ _ v)
      simp [p,List.count_eq_zero_of_not_mem y]
    · have y : x ∉ L i := fun v => p (l _ _ v)
      simp [p,List.count_eq_zero_of_not_mem y]
  rw [a]
  simpa using (Matrix.rank_mul_le_left A B).trans A.rank_le_card_width

end
end GraphCounts.BitLayer.OnePass.Cut
