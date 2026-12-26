import GraphCounts.SparseOverhead

namespace GraphCounts.BitLayer.Sparse
open Finset

def scaleLog (n : ℕ) := logCost (2*n) (ceilingAt n)

theorem scale_mono {d n : ℕ} (l : d ≤ n) : scaleLog d ≤ scaleLog n := by
  unfold scaleLog logCost
  have e : ceilingAt d ≤ ceilingAt n := by
    unfold ceilingAt
    gcongr
  exact Nat.add_le_add_right (Nat.add_le_add (size_mono (by omega)) (size_mono e)) _

theorem price_le (n : ℕ) :
    n.sqrt+1 + (n.sqrt+1)*(n.sqrt+1)*scaleLog n ≤ 4*(n+1)*scaleLog n := by
  have b : 1 ≤ scaleLog n := Nat.succ_pos _
  have l := Nat.sqrt_le_self n
  have s := Nat.sqrt_le n
  have u : n.sqrt+1+(n.sqrt+1)*(n.sqrt+1) ≤ 4*(n+1) := by nlinarith
  have e := Nat.mul_le_mul_right (scaleLog n) u
  rw [add_mul] at e
  exact le_trans (Nat.add_le_add_right (Nat.le_mul_of_pos_right _ b) _) e

variable (B : ℕ → ℕ) {n d C : ℕ}

theorem overhead_le (l : d ≤ n) (v : movement B d ≤ C*(n+1)^2) :
    overhead B (n.sqrt+1) d ≤ 2*(C+26)*(n+1)^3*scaleLog n := by
  have p : n.sqrt+1+(n.sqrt+1)*(n.sqrt+1)*scaleLog d ≤ 4*(n+1)*scaleLog n :=
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (scale_mono l)) _).trans (price_le n)
  have u : movement B d + 2*(5*d^2) ≤ (C+10)*(n+1)^2 := by nlinarith
  calc
    _ ≤ (4*(n+1)*(4*(n+1)*scaleLog n) + ((C+10)*(n+1)^2)*scaleLog n)*(2*(n+1)) :=
      Nat.mul_le_mul (Nat.add_le_add (Nat.mul_le_mul (by omega) p)
        (Nat.mul_le_mul u (scale_mono l))) (by omega)
    _ = _ := by ring

theorem extras_le (h : ∀ d, 1 ≤ d → d ≤ n → movement B d ≤ C*(n+1)^2) :
    extras B (n.sqrt+1) n ≤ (n.sqrt+1)*(2*(C+26)*(n+1)^3*(n.sqrt+1)*scaleLog n) := by
  have e := sum_le_card_nsmul (range n) (fun i => overhead B (n.sqrt+1) (i+1))
    (2*(C+26)*(n+1)^3*scaleLog n) (fun i hi =>
      overhead_le B (mem_range.mp hi) (h _ (by omega) (mem_range.mp hi)))
  rw [card_range,smul_eq_mul] at e
  apply e.trans
  have l : n ≤ (n.sqrt+1)*(n.sqrt+1) := (Nat.lt_succ_sqrt n).le
  apply (Nat.mul_le_mul_right _ l).trans
  exact le_of_eq (by ring)

theorem order_with_variation {N j : ℕ} (h : ∀ d, 1 ≤ d → d ≤ n → movement B d ≤ C*(n+1)^2)
    (q : (N,j) ∈ Fast.schedule (Fast.book B n)) :
    N < 64*(n+1)^2 + totalBits B n + 2*(C+26)*(n+1)^3*(n.sqrt+1)*scaleLog n := by
  have l : 0 < n.sqrt+1 := Nat.succ_pos _
  apply (Nat.mul_lt_mul_left l).mp
  rw [mul_add]
  exact (schedule_bound B _ l q).trans_le (Nat.add_le_add_left (extras_le B h) _)

end GraphCounts.BitLayer.Sparse
