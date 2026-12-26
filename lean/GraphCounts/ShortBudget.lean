import GraphCounts.ShortDecode

/-! Finite bounds for the two schedules. These are bounds on sampled
orders and digit counts, independent of the cost of arithmetic. -/
namespace GraphCounts.BitLayer.Short
open Finset

def blocks (m : ℕ) := ∑ d ∈ range m, length d
def previous (m : ℕ) := ∑ d ∈ range m, height d * (2*d+1)

theorem cap_lower (d : ℕ) : d^2 + 2*d + 1 ≤ cap d := by
  unfold cap height
  apply le_min
  · cases d with
    | zero => decide
    | succ d => nlinarith [Nat.zero_le d]
  · omega

theorem width_bounds (d : ℕ) :
    d^2 + 3*d + 2 ≤ 2*width d ∧
    2*width d ≤ d^2 + 3*d + 4*d*(2*d).size + 2 := by
  have g : width d + skip d = cap d := Nat.sub_add_cancel (skip_lt d).le
  have h := two_choose (d+1)
  unfold skip at g
  have a := cap_lower d
  have b : cap d ≤ d^2 + 2*d + (2*d).size*(2*d) + 1 := min_le_right _ _
  constructor <;> nlinarith only [g,h,a,b]

theorem step_lo (d : ℕ) : (d+1)^4 ≤ d^4 + 4*length d := by
  have h := Nat.mul_le_mul_right (2*d+1) (width_bounds d).1
  unfold length
  nlinarith [Nat.zero_le d]

theorem step_hi {d s : ℕ} (b : (2*d).size ≤ s) :
    d^4 + (4+6*s)*d^3 + 4*length d ≤ (d+1)^4 + (4+6*s)*(d+1)^3 := by
  have h : 2*width d ≤ d^2 + 3*d + 4*d*s + 2 :=
    (width_bounds d).2.trans (Nat.add_le_add
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ b) _) le_rfl)
  have g := Nat.mul_le_mul_right (2*d+1) h
  unfold length
  nlinarith only [g,Nat.zero_le d,Nat.zero_le (d^2),Nat.zero_le s,
    Nat.zero_le (s*d),Nat.zero_le (s*d^2)]

theorem budget (m : ℕ) :
    m^4 ≤ 4*blocks m ∧ 4*blocks m ≤ m^4 + (4+6*(2*m).size)*m^3 := by
  have aux (n : ℕ) (hn : n ≤ m) :
      n^4 ≤ 4*blocks n ∧ 4*blocks n ≤ n^4 + (4+6*(2*m).size)*n^3 := by
    induction n with
    | zero => simp [blocks]
    | succ d ih =>
      have v := ih (by omega)
      rw [show blocks (d+1) = blocks d + length d from sum_range_succ _ _,Nat.mul_add]
      constructor
      · exact (step_lo d).trans (Nat.add_le_add_right v.1 _)
      · exact (Nat.add_le_add_right v.2 _).trans
          (step_hi (Nat.size_le_size (by omega)))
  exact aux m le_rfl

theorem previous_budget (m : ℕ) :
    3*previous m + 8*m^3 = 6*m^4 + 3*m^2 + 2*m := by
  induction m with
  | zero => simp [previous]
  | succ d ih =>
    rw [show previous (d+1) = previous d + height d*(2*d+1) from sum_range_succ _ _,height]
    nlinarith only [ih]

theorem prefix_bound (m : ℕ) :
    4*start m ≤ 256*(m+1)^2 + m^4 + (4+6*(2*m).size)*m^3 := by
  change 4*(64*(m+1)^2 + blocks m) ≤ _
  nlinarith only [(budget m).2]

end GraphCounts.BitLayer.Short
