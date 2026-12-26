import GraphCounts.PrimeSeparate

/-! Finite Newton expansion of q^(xy). All coefficients are rational.
The feature at degree n vanishes below n and is positive at n. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset

def basisQ (q : ℚ) (n x : ℕ) := ∏ i ∈ range n, (q^x-q^i)
def termQ (q : ℚ) (x y n : ℕ) :=
  basisQ q n x * basisQ q n y / basisQ q n n

variable {q : ℚ}

theorem basis_zero (q : ℚ) {n x : ℕ} (h : x < n) : basisQ q n x = 0 :=
  prod_eq_zero (mem_range.mpr h) (sub_self _)

theorem basis_pos (g : 1 < q) (n : ℕ) : 0 < basisQ q n n :=
  prod_pos fun _ h => sub_pos.mpr (pow_lt_pow_right₀ g (mem_range.mp h))

theorem basis_more (q : ℚ) (n x : ℕ) :
    basisQ q (n+1) x = basisQ q n x * (q^x-q^n) := prod_range_succ _ _

theorem basis_shift (q : ℚ) (n x : ℕ) :
    basisQ q (n+1) (x+1) = q^n * basisQ q n x * (q^(x+1)-1) := by
  unfold basisQ
  rw [prod_range_succ']
  simp only [pow_zero]
  have h (i : ℕ) : q^(x+1)-q^(i+1) = q*(q^x-q^i) := by rw [pow_succ',pow_succ',mul_sub]
  simp only [h,prod_mul_distrib,prod_const,card_range]

theorem term_step (g : 1 < q) (x y n : ℕ) :
    termQ q (x+1) y (n+1) = q^(n+1)*termQ q x y (n+1) + (q^y-q^n)*termQ q x y n := by
  have a := (basis_pos g n).ne'
  have b := (basis_pos g (n+1)).ne'
  have c := basis_shift q n n
  have u : basisQ q (n+1) (x+1) =
      q^(n+1)*basisQ q (n+1) x + q^n*(q^(n+1)-1)*basisQ q n x := by
    rw [basis_shift,basis_more,pow_succ q x,pow_succ q n]
    ring
  unfold termQ
  rw [u]
  field_simp
  rw [basis_more q n y,c]
  ring

theorem term_sum_shift (g : 1 < q) (x y r : ℕ) :
    (∑ i ∈ range (r+1), termQ q (x+1) y i) =
      q^y*(∑ i ∈ range r, termQ q x y i) + q^r*termQ q x y r := by
  induction r with
  | zero => simp [termQ,basisQ]
  | succ r ih =>
    rw [sum_range_succ _ (r+1),ih,sum_range_succ (termQ q x y) r,term_step g]
    ring

theorem newton (g : 1 < q) {x r : ℕ} (h : x ≤ r) (y : ℕ) :
    (∑ i ∈ range (r+1), termQ q x y i) = q^(x*y) := by
  induction x with
  | zero =>
    rw [sum_eq_single_of_mem 0 (mem_range.mpr (Nat.succ_pos _))]
    · simp [termQ,basisQ]
    · intro i _ hi
      rw [termQ,basis_zero q (Nat.pos_of_ne_zero hi)]
      simp
  | succ x ih =>
    specialize ih (by omega)
    have z : termQ q x y r = 0 := by
      rw [termQ,basis_zero q (show x < r by omega)]
      simp
    rw [sum_range_succ,z,add_zero] at ih
    rw [term_sum_shift g,z,mul_zero,add_zero,ih,Nat.succ_mul,pow_add,mul_comm]

end GraphCounts.BitLayer.OnePass.Cut
