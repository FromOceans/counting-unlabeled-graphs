import GraphCounts.FactoredDecode

/-! Count all physical probes, including the d extra precision rounds
needed for projection back to the original integer coefficients. -/
namespace GraphCounts.BitLayer.Factored
open Finset

def samples (m : ℕ) := ∑ d ∈ range m, length d

theorem step_lo (d : ℕ) : (d+1)^4 ≤ d^4 + 8*length d + 1 := by
  have h := Nat.mul_le_mul_right d (Short.width_bounds d).1
  unfold length rounds
  nlinarith only [h,Nat.zero_le d,Nat.zero_le (d^2)]

theorem step_hi {d s : ℕ} (b : (2*d).size ≤ s) :
    d^4 + (5+6*s)*d^3 + 8*length d ≤ (d+1)^4 + (5+6*s)*(d+1)^3 := by
  have h : 2*Short.width d ≤ d^2 + 3*d + 4*d*s + 2 :=
    (Short.width_bounds d).2.trans (Nat.add_le_add
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ b) _) le_rfl)
  have g := Nat.mul_le_mul_right d h
  unfold length rounds
  nlinarith only [g,Nat.zero_le d,Nat.zero_le (d^2),Nat.zero_le s,
    Nat.zero_le (s*d),Nat.zero_le (s*d^2)]

theorem budget (m : ℕ) :
    m^4 ≤ 8*samples m + m ∧ 8*samples m ≤ m^4 + (5+6*(2*m).size)*m^3 := by
  have aux (n : ℕ) (hn : n ≤ m) :
      n^4 ≤ 8*samples n + n ∧ 8*samples n ≤ n^4 + (5+6*(2*m).size)*n^3 := by
    induction n with
    | zero => simp [samples]
    | succ d ih =>
      have v := ih (by omega)
      rw [show samples (d+1) = samples d + length d from sum_range_succ _ _,Nat.mul_add]
      constructor
      · have := step_lo d
        omega
      · exact (Nat.add_le_add_right v.2 _).trans (step_hi (Nat.size_le_size (by omega)))
  exact aux m le_rfl

theorem prefix_bound (m : ℕ) :
    8*start m ≤ 512*(m+1)^2 + m^4 + (5+6*(2*m).size)*m^3 := by
  change 8*(64*(m+1)^2 + samples m) ≤ _
  nlinarith only [(budget m).2]

end GraphCounts.BitLayer.Factored
