import GraphCounts.CompactRuns

/-! Near the top of the layer, successive columns finish far apart.
The last crossing of a small width supplies a whole interval of
consecutive interpolation rounds. -/
namespace GraphCounts.BitLayer.Compact
open Taper Triangle Finset

def firstLate (d : ℕ) := (3*d-1)/4
def opened (d i : ℕ) := endAt d (top d i) (zeros d)

theorem late_formula {d k : ℕ} (a : k ≤ d) (b : d < 2*k) :
    ceiling d k + d*k = k^2 + (d^2+k)/2 := by
  have r : d%k = d-k := by
    rw [Nat.mod_eq_sub_mod a,Nat.mod_eq_of_lt (by omega)]
  have z : penalty d k + 2*k^2+d^2 = 3*d*k := by
    unfold penalty
    rw [r]
    have e := Nat.sub_add_cancel a
    have f := Nat.sub_add_cancel (show d-k ≤ k by omega)
    nlinarith only [congrArg (· * d) e,congrArg (· * k) e,congrArg (· * (d-k)) e,
      congrArg (· * (d-k)) f]
  have u : k*(d+1)-penalty d k+2*(d*k) = 2*k^2+d^2+k := by
    have l := (penalty_le a (by omega)).trans
      ((Nat.mul_le_mul_right k (Nat.sub_le d k)).trans_eq (Nat.mul_comm d k))
    have p : penalty d k ≤ k*(d+1) := l.trans (Nat.mul_le_mul_left k (by omega))
    nlinarith only [z,Nat.sub_add_cancel p]
  unfold ceiling
  omega

theorem late_step {d i : ℕ} (a : firstLate d ≤ i) (b : i+1 < d) :
    top d i + d/2 ≤ top d (i+1) := by
  unfold firstLate at a
  have e := late_formula (d := d) (k := i+1) (by omega) (by omega)
  have f := late_formula (d := d) (k := i+1+1) (by omega) (by omega)
  unfold top sharpTop col
  rw [← add_assoc (d+1) i 1,Nat.mul_add d.size (d+1+i),Nat.mul_one]
  rw [Nat.mul_add d (i+1) 1,Nat.mul_one,show (i+1+1)^2 = (i+1)^2+2*(i+1)+1 by ring] at f
  omega

theorem initial_width {d : ℕ} (b : 64 ≤ d) :
    firstLate d+1+d/10 ≤ opened d (firstLate d) := by
  let k := firstLate d+1
  have e : 3*d ≤ 4*k ∧ 4*k ≤ 3*d+3 := by unfold k firstLate; omega
  let t := 2*(k+d/10)-d
  have g : 4*t ≤ 3*d := by unfold t; omega
  have l : k+d/10 ≤ d := by omega
  have m : k+d/10-1 < d := by omega
  have f : zeros d (k+d/10-1) ≤ top d (firstLate d) := by
    have u := late_formula (d := d) (k := k) (by omega) (by omega)
    have w : 9*d^2 ≤ 16*k^2 := by nlinarith only [Nat.pow_le_pow_left e.1 2]
    have p : 16*t^2 ≤ 9*d^2 := by nlinarith only [Nat.pow_le_pow_left g 2]
    have y : 16*(t.choose 2) ≤ 16*ceiling d k := by
      have z : d^2+k ≤ 2*((d^2+k)/2)+1 := by omega
      nlinarith only [u,w,p,z,two_choose t,Nat.mul_le_mul_left d e.2,
        Nat.mul_le_mul_left d b,b,Nat.zero_le t,Nat.zero_le k]
    have s : 1 ≤ d.size := Nat.size_pos.mpr (by omega)
    have v := Nat.mul_le_mul_right (d+1+firstLate d) s
    rw [one_mul] at v
    rw [zeros,forced,Nat.sub_add_cancel (by omega : 1 ≤ k+d/10)]
    change t.choose 2 + (k+d/10) ≤ 1+d.size*(d+1+firstLate d)+ceiling d k
    omega
  have := (end_iff (zeros_mono d) m).mpr f
  change k+d/10 ≤ endAt d (top d (firstLate d)) (zeros d)
  omega

end GraphCounts.BitLayer.Compact
