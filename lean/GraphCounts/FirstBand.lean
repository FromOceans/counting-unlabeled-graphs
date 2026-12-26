import GraphCounts.TriangleBudget

/-! A finite improvement to the leading coefficient using just the
quotient-one interval. The actual scheme saves bits in all intervals. -/
namespace GraphCounts.BitLayer.Triangle
open Finset

def band (d m : ℕ) := ∑ e ∈ range (m+1), e*(d-2*e)

theorem band_sum {d m : ℕ} (b : 2*m ≤ d) :
    6*band d m + 2*m*(m+1)*(2*m+1) = 3*d*m*(m+1) := by
  induction m with
  | zero => simp [band]
  | succ m ih =>
    rw [show band d (m+1) = band d m + (m+1)*(d-2*(m+1)) from sum_range_succ _ _]
    nlinarith only [ih (by omega),congrArg (fun z => z*(m+1)) (Nat.sub_add_cancel b)]

theorem band_lower (d : ℕ) : d^3 ≤ 24*band d (d/2) + 4*d := by
  have s := band_sum (m := d/2) (d := d) (by omega)
  have p : d = 2*(d/2) ∨ d = 2*(d/2)+1 := by omega
  generalize d/2 = m at p s ⊢
  rcases p with rfl | rfl <;> nlinarith only [s,Nat.zero_le m]

theorem band_le (d : ℕ) : band d (d/2) ≤ ∑ i ∈ range d, penalty d (i+1) := by
  by_cases a : d = 0
  · simp [a,band]
  rw [← sum_range_reflect (fun i => penalty d (i+1)) d]
  apply le_trans (b := ∑ e ∈ range d, e*(d-2*e))
  · exact sum_le_sum_of_subset (range_mono (by omega))
  apply sum_le_sum
  intro e he
  have h := mem_range.mp he
  rw [show d-1-e+1 = d-e by omega]
  by_cases b : 2*e < d
  · have t : d%(d-e) = e := by
      rw [Nat.mod_eq_sub_mod (by omega : d-e ≤ d), show d-(d-e) = e by omega,
        Nat.mod_eq_of_lt (by omega)]
    unfold penalty
    rw [t,show d-e-e = d-2*e by omega]
  · simp [Nat.sub_eq_zero_of_le (by omega : d ≤ 2*e)]

theorem band_total (m : ℕ) :
    m^4 ≤ 96*(∑ d ∈ range m, ∑ i ∈ range d, penalty d (i+1)) + 6*m^3 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ]
    nlinarith only [ih,band_lower m,band_le m,Nat.zero_le (m^2),Nat.zero_le m]

theorem improved_budget (m : ℕ) :
    192*total m ≤ 7*m^4 + 326*((2*m).size+1)*m^3 := by
  nlinarith only [saved m,band_total m,(wide_budget m).2,Nat.zero_le ((2*m).size*m^3)]

end GraphCounts.BitLayer.Triangle
