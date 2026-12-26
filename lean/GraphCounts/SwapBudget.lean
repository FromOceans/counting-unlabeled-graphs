import GraphCounts.SwapSavings

/-! Two-sided finite estimates for the schedule that uses both ends
of the support interval. -/
namespace GraphCounts.BitLayer.Taper
open Finset

def probes (m : ℕ) := ∑ d ∈ range m, cost d
def firstOrder (d : ℕ) := 64*(d+1)^2 + probes d

theorem cost_le (d : ℕ) : cost d ≤ length d := by
  rw [← length_eq]
  exact sum_le_sum (fun t _ => Nat.mul_le_mul_left _ (live_le d t))

theorem first_hi (d : ℕ) : firstOrder d ≤ base d :=
  (Nat.add_le_add_left (sum_le_sum (s := range d) (fun i _ => cost_le i)) _).trans (start_hi d)

theorem cost_step {d s : ℕ} (h : (2*d).size ≤ s) :
    (d+1)^4+40*(s+1)*d^3 ≤ d^4+24*cost d+40*(s+1)*(d+1)^3 ∧
    d^4+40*(s+1)*d^3+24*cost d ≤ (d+1)^4+40*(s+1)*(d+1)^3 := by
  have p : pad d ≤ s := by unfold pad; omega
  have r : d.size ≤ s := (Nat.size_le_size (by omega)).trans h
  have w : slack d ≤ s*d+2*d+2*s+3 := by
    unfold slack extra slope
    have := Nat.mul_le_mul_right d r
    omega
  obtain ⟨u,v⟩ := cost_bounds d
  obtain ⟨a,b⟩ := bounds h
  obtain ⟨e,f⟩ := zeros_bounds d
  constructor
  · nlinarith only [a,u,f,Nat.mul_le_mul_right (d^2) p,
      Nat.zero_le d,Nat.zero_le (d^2),Nat.zero_le s,Nat.zero_le (s*d),Nat.zero_le (s*d^2)]
  · nlinarith only [b,v,e,Nat.mul_le_mul_right d w,
      Nat.zero_le d,Nat.zero_le (d^2),Nat.zero_le s,Nat.zero_le (s*d),Nat.zero_le (s*d^2)]

theorem probe_budget (m : ℕ) :
    m^4 ≤ 24*probes m + 40*((2*m).size+1)*m^3 ∧
    24*probes m ≤ m^4 + 40*((2*m).size+1)*m^3 := by
  have aux (n : ℕ) (h : n ≤ m) :
      n^4 ≤ 24*probes n + 40*((2*m).size+1)*n^3 ∧
      24*probes n ≤ n^4 + 40*((2*m).size+1)*n^3 := by
    induction n with
    | zero => simp [probes]
    | succ d ih =>
      have e := ih (by omega)
      have v := cost_step (d := d) (s := (2*m).size) (Nat.size_le_size (by omega))
      rw [show probes (d+1) = probes d + cost d from sum_range_succ _ _,Nat.mul_add]
      constructor <;> omega
  exact aux m le_rfl

theorem first_bound (m : ℕ) :
    24*firstOrder m ≤ 1536*(m+1)^2 + m^4 + 40*((2*m).size+1)*m^3 := by
  unfold firstOrder
  nlinarith only [(probe_budget m).2]

end GraphCounts.BitLayer.Taper
