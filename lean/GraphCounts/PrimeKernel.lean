import GraphCounts.PrimeNewton

/-! A rational sum of squares for the product kernel. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset

abbrev Point (d : ℕ) := Fin d → ℕ
def grid (d r : ℕ) := Fintype.piFinset (fun _ : Fin d => range (r+1))

variable {d : ℕ}

def feat (q : Fin d → ℚ) (a x : Point d) := ∏ i, basisQ (q i) (a i) (x i)
def kernel (q : Fin d → ℚ) (x y : Point d) := ∏ i, (q i)^(x i*y i)

theorem feat_pos {q : Fin d → ℚ} (h : ∀ i, 1 < q i) (x : Point d) :
    0 < feat q x x := prod_pos fun i _ => basis_pos (h i) _

theorem feat_le {q : Fin d → ℚ} {a x : Point d} (h : feat q a x ≠ 0) (i : Fin d) :
    a i ≤ x i := by
  by_contra! u
  exact h (prod_eq_zero (mem_univ i) (basis_zero (q i) u))

theorem expansion {q : Fin d → ℚ} {x : Point d} (g : ∀ i, 1 < q i)
    (r : ℕ) (h : ∀ i, x i ≤ r) (y : Point d) :
    kernel q x y = ∑ a ∈ grid d r, feat q a x * feat q a y / feat q a a := by
  unfold kernel
  calc
    _ = ∏ i, ∑ j ∈ range (r+1), termQ (q i) (x i) (y i) j :=
      prod_congr rfl fun i _ => (newton (g i) (h i) _).symm
    _ = _ := by
      rw [prod_univ_sum (fun _ : Fin d => range (r+1))
        (fun i j => termQ (q i) (x i) (y i) j)]
      apply sum_congr rfl
      intro a _
      simp only [termQ,prod_div_distrib,prod_mul_distrib,feat]

variable {α : Type} {S : Finset α} {q : Fin d → ℚ} {x : α → Point d}

theorem weighted_row (g : ∀ i, 1 < q i) (r : ℕ) (h : ∀ i ∈ S, ∀ j, x i j ≤ r)
    (c : α → ℚ) (y : Point d) :
    (∑ i ∈ S, c i * kernel q (x i) y) =
      ∑ a ∈ grid d r, (∑ i ∈ S, c i * feat q a (x i)) * feat q a y / feat q a a := by
  calc
    _ = ∑ i ∈ S, ∑ a ∈ grid d r, c i * (feat q a (x i) * feat q a y / feat q a a) := by
      apply sum_congr rfl
      intro i hi
      rw [expansion g r (h i hi),mul_sum]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro a _
      rw [sum_mul,div_eq_mul_inv,sum_mul]
      exact sum_congr rfl fun i _ => by ring

theorem square_sum (g : ∀ i, 1 < q i) (r : ℕ) (h : ∀ i ∈ S, ∀ j, x i j ≤ r)
    (c : α → ℚ) :
    (∑ j ∈ S, c j * ∑ i ∈ S, c i * kernel q (x i) (x j)) =
      ∑ a ∈ grid d r, (∑ i ∈ S, c i * feat q a (x i))^2 / feat q a a := by
  simp_rw [weighted_row g r h c]
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [sq,sum_mul,div_eq_mul_inv,sum_mul]
  exact sum_congr rfl fun i _ => by ring

end GraphCounts.BitLayer.OnePass.Cut
