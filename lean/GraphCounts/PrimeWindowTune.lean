import GraphCounts.PrimeWindowBound
import GraphCounts.PrimeGridSharp

/-! Choose the number of windows from the same scale parameter
as in the lower bound. The exposed bound only uses natural numbers. -/
namespace GraphCounts.BitLayer.OnePass.Cut

def windowCount (D : ℕ) := gridScale D / 2 - 8
def windowGain (d q : ℕ) := min d ((q*d).sqrt - (4*q + windowFee d q))

theorem gain_windows (n m d q : ℕ) (h : n ≤ 2^(2*d)) :
    (evaluate n m).2.size ≤ limit d (windowGain d q) ∧
      calls n m ≤ limit d (windowGain d q) := by
  by_cases t : windowGain d q = 0
  · rw [t]
    exact subexp n m d 0 h (by simp)
  have a : 0 < q := by
    by_contra! z
    have v : q = 0 := by omega
    exact t (by simp [windowGain,v])
  apply window_bound n m d (windowGain d q) q h (min_le_left _ _) a
  unfold windowGain at *
  omega

theorem size_double {r : ℕ} (u : 0 < r) : 2^r.size ≤ 2*r := by
  have b := Nat.size_pos.mpr u
  have p := Nat.lt_size.mp (show r.size-1 < r.size by omega)
  conv_lhs => rw [show r.size = r.size-1+1 by omega,pow_succ']
  exact Nat.mul_le_mul_left _ p

theorem scale_pow {D : ℕ} (h : 32 ≤ D.size) :
    2^gridScale D ≤ 4*D*gridScale D := by
  have v := size_double (Nat.size_pos.mp (by omega : 0 < D.size))
  have a := size_double (by omega : 0 < D.size)
  unfold gridScale
  rw [pow_add]
  apply (Nat.mul_le_mul v a).trans
  nlinarith

theorem window_tail {D t k q : ℕ} (h : 32 ≤ D.size)
    (e : t = gridScale D) (p : 64 ≤ t) (r : t ≤ k) (u : D < (k+1)^2*t)
    (z : q = t/2-8) : 16*(2^q/q) ≤ k := by
  have w : 2^(2*q+16) ≤ 4*D*t :=
    (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show 2*q+16 ≤ gridScale D by omega)).trans (by rw [e]; exact scale_pow h)
  have v : D ≤ 4*k^2*t := by
    apply u.le.trans
    apply Nat.mul_le_mul_right
    nlinarith
  have b : (64*2^q)^2 ≤ (k*t)^2 := by
    rw [pow_add,Nat.mul_comm 2 q,pow_mul] at w
    nlinarith only [w,Nat.mul_le_mul_right t v]
  have x : 64*2^q ≤ k*t := le_of_not_gt fun a => (not_lt_of_ge b)
    (Nat.pow_lt_pow_left a (by decide))
  have l : t ≤ 4*q := by omega
  have j := Nat.mul_le_mul_left k l
  have a := Nat.div_mul_le_self (2^q) q
  apply Nat.le_of_mul_le_mul_right _ (show 0 < q by omega)
  nlinarith only [x,j,a]

theorem window_overhead {D d t k q : ℕ} (h : 32 ≤ D.size)
    (e : t = gridScale D) (p : 64 ≤ t) (r : t ≤ k) (u : D < (k+1)^2*t)
    (z : q = t/2-8) (v : d = D/2+1) : 4*q+windowFee d q ≤ 32*k := by
  have y := window_tail h e p r u z
  have f : (2*d).size ≤ D.size+1 := by
    apply Nat.size_le.mpr
    rw [pow_succ']
    have := Nat.lt_size_self D
    have := Nat.size_pos.mp (by omega : 0 < D.size)
    omega
  unfold gridScale at e
  unfold windowFee
  omega

end GraphCounts.BitLayer.OnePass.Cut
