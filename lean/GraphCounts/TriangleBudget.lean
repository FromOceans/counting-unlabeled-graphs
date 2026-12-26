import GraphCounts.TriangleGraph

/-! Quantify the difference between compact consecutive sampling and
the wider baseline windows, then account for discrete losses. -/
namespace GraphCounts.BitLayer.Triangle
open Finset Taper

theorem overhead_le {d m : ℕ} (a : d < m) :
    cost d ≤ wideBits d + 8*((2*m).size+1)*m^2 := by
  have x : d.size ≤ (2*m).size := Nat.size_le_size (by omega)
  have p : pad d ≤ (2*m).size :=
    (Nat.sub_le _ _).trans (Nat.size_le_size (by omega))
  have y : slope d ≤ m+2+(2*m).size := by unfold Taper.slope; omega
  have z : extra d ≤ (2*m).size*m+m+1 := Nat.add_le_add
    (Nat.add_le_add (Nat.mul_le_mul x a.le) a.le) le_rfl
  apply (overhead d).2.trans
  apply Nat.add_le_add_left
  apply (Nat.mul_le_mul a.le (Nat.add_le_add (Nat.mul_le_mul a.le p)
    (Nat.add_le_add (Nat.add_le_add z y) p))).trans
  have e : m ≤ m*m := Nat.le_mul_of_pos_left _ (by omega)
  nlinarith only [e,Nat.mul_le_mul_left (2*m).size e,Nat.zero_le (m*m),
    Nat.zero_le ((2*m).size*(m*m))]

theorem wide_comparison (m : ℕ) :
    wideTotal m ≤ probes m ∧ probes m ≤ wideTotal m + 8*((2*m).size+1)*m^3 := by
  refine ⟨sum_le_sum (fun i _ => (overhead i).1),?_⟩
  have e := sum_le_sum (s := range m) (fun _ hi => overhead_le (mem_range.mp hi))
  rw [sum_add_distrib,sum_const,card_range,smul_eq_mul] at e
  unfold probes wideTotal
  apply e.trans
  exact le_of_eq (by ring)

theorem wide_budget (m : ℕ) :
    m^4 ≤ 24*wideTotal m + 232*((2*m).size+1)*m^3 ∧
    24*wideTotal m ≤ m^4 + 40*((2*m).size+1)*m^3 := by
  obtain ⟨u,v⟩ := probe_budget m
  obtain ⟨a,b⟩ := wide_comparison m
  constructor <;> nlinarith only [u,v,a,b]

theorem saved (m : ℕ) :
    2*total m + ∑ d ∈ range m, ∑ i ∈ range d, penalty d (i+1) ≤ 2*wideTotal m := by
  unfold total wideTotal
  rw [mul_sum,← sum_add_distrib,mul_sum]
  apply sum_le_sum
  intro d _
  unfold bits wideBits
  rw [mul_sum,← sum_add_distrib,mul_sum]
  exact sum_le_sum (fun _ h => savings (mem_range.mp h))

theorem comparison (m : ℕ) : total m ≤ wideTotal m ∧ wideTotal m ≤ probes m := by
  have := saved m
  exact ⟨by omega,(wide_comparison m).1⟩

theorem budget (m : ℕ) :
    24*total m ≤ m^4 + 40*((2*m).size+1)*m^3 := by
  exact (Nat.mul_le_mul_left _ (comparison m).1).trans (wide_budget m).2

end GraphCounts.BitLayer.Triangle
