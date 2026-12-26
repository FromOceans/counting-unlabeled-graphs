import GraphCounts.PrimeDual

/-! Generate certificate weights by rounding each required weight
upward. Integer comparisons suffice, even for poor dual candidates. -/
namespace GraphCounts.BitLayer.Extremal

def roundUp (n b : ℕ) := (n+b-1)/b

theorem roundUp_bounds (n b : ℕ) (h : 0 < b) :
    n ≤ b*roundUp n b ∧ b*roundUp n b < n+b := by
  have g := Nat.mul_div_le (n+b-1) b
  have t := Nat.lt_mul_div_succ (n+b-1) h
  rw [Nat.mul_succ] at t
  unfold roundUp
  omega

def makeDual (d D L M : ℕ) : Dual d where
  D := max 1 D
  lam := L
  mu := M
  w := fun p => roundUp (L-(p-1)*M) (p-1)
  pos := by omega
  valid := by
    intro p hp
    have v := (Finset.mem_filter.mp hp).2.two_le
    have := (roundUp_bounds (L-(p-1)*M) (p-1) (by omega)).1
    rw [mul_add]
    omega

def Dual.zeros {d : ℕ} (c : Dual d) (k : ℕ) :=
  let gain := 2*c.D*c.lam*k + c.D^2*(2*k-d)
  let loss := c.cost + 2*c.D*c.mu*d
  roundUp (gain-loss) (2*c.D^2)

theorem Dual.zeros_ok {d : ℕ} (c : Dual d) (k : ℕ) :
    2^(c.zeros k) ∣ Short.reduced d (d+k) := by
  let gain := 2*c.D*c.lam*k + c.D^2*(2*k-d)
  let loss := c.cost + 2*c.D*c.mu*d
  have p := c.pos
  have b : 0 < 2*c.D^2 := by positivity
  have t : 2*c.D^2*c.zeros k < (gain-loss) + 2*c.D^2 :=
    (roundUp_bounds (gain-loss) _ b).2
  by_cases h : loss ≤ gain
  · apply c.divides
    unfold Dual.certifies
    unfold gain loss at h t
    omega
  · have v : c.zeros k = 0 := by
      by_contra! u
      have := Nat.le_mul_of_pos_right (2*c.D^2) (Nat.pos_of_ne_zero u)
      omega
    rw [v,pow_zero]
    exact one_dvd _

end GraphCounts.BitLayer.Extremal
