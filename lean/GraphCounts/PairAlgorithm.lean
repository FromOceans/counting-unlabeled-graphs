import GraphCounts.DerangementRows

/-! Compute the relaxed upper envelope directly, including parity.
Natural division rounds the two-point score down before taking its
maximum over all feasible supports. -/
namespace GraphCounts.BitLayer.Extremal
open Finset

def radius (k x y A B C : ℕ) :=
  (A^2*x+2*A*B*x.gcd y+B^2*y-C*(A*(x%2)+B*(y%2)))/(2*C^2) - k.choose 2

theorem radius_test {k x y A B C t : ℕ} (h : 0 < C) (a : radius k x y A B C ≤ t) :
    test (2*(k.choose 2 + t + 1)) x y A B C := by
  unfold radius at a
  have e : (A^2*x+2*A*B*x.gcd y+B^2*y-C*(A*(x%2)+B*(y%2)))/(2*C^2) <
      k.choose 2 + t + 1 := by omega
  have q := (Nat.div_lt_iff_lt_mul (by positivity : 0 < 2*C^2)).mp e
  rw [show (k.choose 2+t+1)*(2*C^2) = C^2*(2*(k.choose 2+t+1)) by ring] at q
  unfold test
  omega

def rightEnd (d k x : ℕ) :=
  if x < 2 then 0
  else if k*x = d+k then radius k x x k 0 1
  else if k*x < d+k then
    (range (d+2)).sup (fun y => if d+k < k*y then
      radius k x y (k*y-(d+k)) (d+k-k*x) (y-x) else 0)
  else 0

def maxExponent (d k : ℕ) := (range (d+2)).sup (rightEnd d k)

theorem pair_certificate (d k : ℕ) :
    Upper d k (2*(k.choose 2 + maxExponent d k + 1)) := by
  constructor
  · intro x a b e
    apply radius_test (C := 1) (Nat.succ_pos _)
    have v : rightEnd d k x ≤ maxExponent d k :=
      le_sup (f := rightEnd d k) (mem_range.mpr (by omega : x < d+2))
    rwa [rightEnd,if_neg (not_lt_of_ge a),if_pos e] at v
  · intro x y a b _ c e f
    have l : x < y := by
      by_contra! i
      have := Nat.mul_le_mul_left k i
      omega
    apply radius_test (C := y-x) (Nat.sub_pos_of_lt l)
    have v : rightEnd d k x ≤ maxExponent d k :=
      le_sup (f := rightEnd d k) (mem_range.mpr (by omega : x < d+2))
    rw [rightEnd,if_neg (not_lt_of_ge a),if_neg (ne_of_lt e),if_pos e] at v
    have t := (Finset.sup_le_iff.mp v) y (mem_range.mpr (by omega))
    rwa [if_pos f] at t

def cap (d k : ℕ) := (familySize d k).size + maxExponent d k

theorem cap_ok (d k : ℕ) (a : 0 < k) : Short.reduced d (d+k) < 2^cap d k :=
  table_cap (t := maxExponent d k) (pair_certificate d k) a

end GraphCounts.BitLayer.Extremal
