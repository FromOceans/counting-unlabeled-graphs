import GraphCounts.SparseAmortized

/-! A uniform bound for the last requested graph order. The tuning
parameter affects only the estimate, never the bit being requested. -/
namespace GraphCounts.BitLayer.Sparse
open Finset

variable (B : ℕ → ℕ)

def ceilingAt (d : ℕ) := 64*(d+1)^4 + 5*d^2*(2*d+1)

def movement (d : ℕ) :=
  (endpoints B d).variation (2*d) ((endpoints B d).top (2*d))

def overhead (a d : ℕ) :=
  let L := logCost (2*d) (ceilingAt d)
  ((2*(2*d+1)+1)*(a+a*a*L) + (movement B d+2*(5*d^2))*L)*(2*d+1)

theorem layer_bound (a d : ℕ) (hd : 1 ≤ d) :
    a*(layer B d).stop ≤ a*(origin B d + perLayer B d) + overhead B a d := by
  let F := endpoints B d
  let h := F.top (2*d)
  have e : F.demand (2*d) h = perLayer B d :=
    (layer_valid B d).count.symm.trans (layer_card _ _)
  have l : 2*d < origin B d := by nlinarith [origin_min B d]
  have z : h ≤ 5*d^2 := top_bound B hd
  have m : origin B d + h*(2*d+1) ≤ ceilingAt d :=
    Nat.add_le_add ((layer_valid B d).lower.trans (order_bound B d)) (Nat.mul_le_mul_right _ z)
  have r := F.layout_bound d a (ceilingAt d) (origin B d) l h m
  rw [e] at r
  apply r.trans
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_right
  apply (F.charge_bound d a (ceilingAt d) h).trans
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.add_le_add_left
    (Nat.mul_le_mul_left 2 z) _)) _

def extras (a n : ℕ) := ∑ i ∈ range n, overhead B a (i+1)

theorem stop_bound (a n : ℕ) :
    a*(layer B n).stop ≤ a*(64*(n+1)^2 + totalBits B n) + extras B a n := by
  induction n with
  | zero =>
    have h := layer_width B 0
    rw [origin] at h
    simp only [zero_pow (by decide : 2 ≠ 0),mul_zero,zero_mul,add_zero] at h
    simpa [totalBits,extras] using Nat.mul_le_mul_left a h
  | succ n ih =>
    have e : a*origin B (n+1) ≤ a*(64*(n+2)^2+totalBits B n)+extras B a n := by
      rw [origin,← show layer B n = layerAt B n (origin B n) from rfl]
      rcases le_total (64*(n+2)^2) (layer B n).stop with u|u
      · rw [max_eq_right u]
        exact ih.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _
          (Nat.add_le_add_right (Nat.mul_le_mul_left 64
            (Nat.pow_le_pow_left (by omega) 2)) _)) _)
      rw [max_eq_left u]
      exact (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _)
    have f := layer_bound B a (n+1) (by omega)
    have x : totalBits B (n+1) = totalBits B n + perLayer B (n+1) := sum_range_succ _ _
    have y : extras B a (n+1) = extras B a n + overhead B a (n+1) := sum_range_succ _ _
    rw [x,y]
    linarith only [e,f]

theorem schedule_bound {n N j : ℕ} (a : ℕ) (ha : 0 < a)
    (h : (N,j) ∈ Fast.schedule (Fast.book B n)) :
    a*N < a*(64*(n+1)^2 + totalBits B n) + extras B a n :=
  (Nat.mul_lt_mul_of_pos_left (prefix_fits B n N ((Fast.requested _ _ _ _).mp h).1).2 ha).trans_le
    (stop_bound B a n)

end GraphCounts.BitLayer.Sparse
