import GraphCounts.TwoPoint

/-! Finite tests for a strict upper bound on twice the orbit count.
The parity term is kept in both the original and relaxed objectives. -/
namespace GraphCounts.BitLayer.Extremal
open Decode

def test (H x y A B C : ℕ) : Prop :=
  A^2*x+2*A*B*x.gcd y+B^2*y < C^2*H + C*(A*(x%2)+B*(y%2))

structure Upper (d k H : ℕ) : Prop where
  single : ∀ x, 2 ≤ x → x ≤ d+1 → k*x = d+k → test H x x k 0 1
  pair : ∀ x y, 2 ≤ x → x ≤ d+1 → 2 ≤ y → y ≤ d+1 →
    k*x < d+k → d+k < k*y →
    test H x y (k*y-(d+k)) (d+k-k*x) (y-x)

def score (L : List ℕ) (k H x : ℕ) : ℤ :=
  (k:ℤ)*(2*(F x L:ℤ) - (↑(x%2) : ℤ)) - (G L L + (H:ℤ))

theorem score_test {d k H x y A B C : ℕ} {L : List ℕ}
    (h : ∀ z ∈ L, 0 < z ∧ z ≤ d+1) (hx : 0 < x ∧ x ≤ d+1) (hy : 0 < y ∧ y ≤ d+1)
    (a : 0 < k) (m : A+B = k*C) (v : test H x y A B C) :
    (A:ℤ)*score L k H x + B*score L k H y < 0 := by
  have z := (tangent h hx hy A B C).trans_lt (Nat.add_lt_add_left v (C^2*G L L))
  have i : 2*(A*F x L+B*F y L) < C*(G L L+H) + (A*(x%2)+B*(y%2)) := by
    by_contra! e
    nlinarith only [z,Nat.mul_le_mul_left C e]
  have r : k*(2*(A*F x L+B*F y L)) < (A+B)*(G L L+H) + k*(A*(x%2)+B*(y%2)) := by
    rw [m]
    nlinarith only [Nat.mul_lt_mul_of_pos_left i a]
  have j : (k:ℤ)*(2*(A*(F x L:ℤ)+B*(F y L:ℤ))) <
      ((A:ℤ)+B)*(G L L+(H:ℤ)) + k*(A*(↑(x%2):ℤ)+B*(↑(y%2):ℤ)) := by
    exact_mod_cast r
  unfold score
  linarith only [j]

theorem score_sum (L R : List ℕ) (k H : ℕ) :
    (R.map (score L k H)).sum =
      (k:ℤ)*(2*(G L R:ℤ)-(oddCount R:ℤ)) - R.length*(G L L+(H:ℤ)) := by
  induction R with
  | nil => simp [G,F,oddCount]
  | cons x R ih =>
    have e : oddCount (x::R) = x%2 + oddCount R := rfl
    rw [List.map_cons,List.sum_cons,ih,G_cons,e,List.length_cons]
    unfold score
    push_cast
    ring

theorem Upper.energy_lt {d k H : ℕ} {L : List ℕ}
    (v : Upper d k H) (a : 0 < k) (u : ∀ z ∈ L, 2 ≤ z)
    (s : L.sum = d+k) (l : L.length = k) : 2*energy L < H := by
  have b := cycle_bounds u (d := d) (by rwa [l])
  have h (z : ℕ) (hz : z ∈ L) : 0 < z ∧ z ≤ d+1 :=
    ⟨lt_of_lt_of_le (by decide : 0 < 2) (u _ hz),(b z hz).2⟩
  let w := fun x : ℕ => (↑(k*x):ℤ) - ↑(d+k)
  have z : (L.map w).sum = 0 := by
    have m (R : List ℕ) : (R.map w).sum = (k:ℤ)*R.sum - R.length*↑(d+k) := by
      induction R with
      | nil => simp
      | cons x R ih =>
        rw [List.map_cons,List.sum_cons,ih,List.length_cons,List.sum_cons]
        unfold w
        push_cast
        ring
    rw [m,l,s,sub_self]
  have t : (L.map (score L k H)).sum < 0 := by
    apply strict_test w _ L z (by omega) (↑(k*(d+1))+1) (by omega)
    · intro x _ y hy
      have := Nat.mul_le_mul_left k (h y hy).2
      unfold w
      omega
    · intro x hx e
      unfold w at e
      have g := v.single x (u x hx) (h x hx).2 (by omega)
      have f := score_test h (h x hx) (h x hx) a (by simp) g
      simp only [Nat.cast_zero,zero_mul,add_zero] at f
      by_contra! i
      exact (not_lt_of_ge (mul_nonneg (by positivity) i)) f
    · intro x hx y hy i j
      unfold w at *
      have m : k*x < d+k := by omega
      have n : d+k < k*y := by omega
      have r : x < y := by
        by_contra! e
        have := Nat.mul_le_mul_left k e
        omega
      have e : k*y-(d+k)+(d+k-k*x) = k*(y-x) := by rw [Nat.mul_sub]; omega
      have f := score_test h (h x hx) (h y hy) a e
        (v.pair x y (u _ hx) (h x hx).2 (u _ hy) (h y hy).2 m n)
      rw [Nat.cast_sub n.le,Nat.cast_sub m.le] at f
      linarith only [f]
  rw [score_sum,l,← energy_eq] at t
  push_cast at t
  by_contra! i
  have g : (k:ℤ)*H ≤ (k:ℤ)*(2*energy L) := by exact_mod_cast Nat.mul_le_mul_left k i
  linarith only [g,t]

end GraphCounts.BitLayer.Extremal
