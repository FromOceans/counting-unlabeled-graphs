import GraphCounts.TaperRow

/-! Each stage has one fewer active column. Summing the triangular
part of the schedule gives the leading term m^4/16. -/
namespace GraphCounts.BitLayer.Taper
open Finset

def length (d : ℕ) := (pad d + slope d) * (d+1).choose 2 + extra d*d
def samples (m : ℕ) := ∑ d ∈ range m, length d
def start (d : ℕ) := 64*(d+1)^2 + samples d

theorem sum_width (d : ℕ) : ∑ t ∈ range d, (d-t) = (d+1).choose 2 := by
  induction d with
  | zero => decide
  | succ d ih =>
    rw [sum_range_succ',Nat.choose_succ_succ,Nat.choose_one_right]
    simp only [Nat.add_sub_add_right,Nat.sub_zero,ih]
    exact add_comm _ _

theorem length_eq (d : ℕ) : ∑ t ∈ range d, rounds d t * (d-t) = length d := by
  simp only [(duration _ _).1,add_mul,ite_mul,zero_mul,sum_add_distrib,← mul_sum,sum_width]
  cases d with
  | zero => simp [length]
  | succ d =>
    rw [sum_eq_single_of_mem 0 (mem_range.mpr (Nat.succ_pos _))]
    · simp [length,add_mul]
    · intro i _ h; simp [h]

theorem size_cap (d : ℕ) : (2*d).size ≤ d+1 :=
  Nat.size_le.mpr ((twice d).trans_lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self d)))

theorem bounds {d s : ℕ} (b : (2*d).size ≤ s) :
    d^3+5*d^2+4*d ≤ 4*length d ∧
    4*length d ≤ d^3+(8*s+9)*d^2+(4*s+8)*d := by
  have u : 2*(d+1).choose 2 = d*d+d := by nlinarith [two_choose (d+1)]
  have v : 4*length d = 2*(pad d+slope d)*(d*d+d) + 4*extra d*d := by
    rw [← u,length]; ring
  have lo : d ≤ 2*(pad d+slope d) := by unfold slope; omega
  have w : d.size ≤ s := (Nat.size_le_size (by omega)).trans b
  have hi : 2*(pad d+slope d) ≤ 4*s+d+4 := by unfold pad slope; omega
  rw [v]
  unfold extra
  constructor
  · nlinarith only [Nat.mul_le_mul_right (d*d+d) lo,Nat.zero_le (d.size*d^2)]
  · nlinarith only [Nat.mul_le_mul_right (d*d+d) hi,Nat.mul_le_mul_right (d^2) w]

theorem start_hi (d : ℕ) : start d ≤ base d := by
  have t (k : ℕ) : samples k ≤ 2*k^4 := by
    induction k with
    | zero => simp [samples]
    | succ k ih =>
      rw [show samples (k+1) = samples k + length k from sum_range_succ _ _]
      nlinarith only [ih,(bounds (size_cap k)).2,Nat.zero_le k,Nat.zero_le (k^2),Nat.zero_le (k^3)]
  exact Nat.add_le_add_left (t d) _

theorem budget (m : ℕ) :
    m^4 ≤ 16*samples m + m ∧ 16*samples m ≤ m^4+(20*(2*m).size+20)*m^3 := by
  have aux (n : ℕ) (hn : n ≤ m) :
      n^4 ≤ 16*samples n + n ∧ 16*samples n ≤ n^4+(20*(2*m).size+20)*n^3 := by
    induction n with
    | zero => simp [samples]
    | succ d ih =>
      obtain ⟨v,w⟩ := ih (by omega)
      obtain ⟨l,u⟩ := bounds (d := d) (s := (2*m).size) (Nat.size_le_size (by omega))
      rw [show samples (d+1) = samples d + length d from sum_range_succ _ _]
      constructor
      · nlinarith only [v,l,Nat.zero_le d,Nat.zero_le (d^2)]
      · nlinarith only [w,u,Nat.zero_le d,Nat.zero_le (d^2),Nat.zero_le (2*m).size,
          Nat.zero_le ((2*m).size*d),Nat.zero_le ((2*m).size*d^2)]
  exact aux m le_rfl

theorem prefix_bound (m : ℕ) :
    16*start m ≤ 1024*(m+1)^2 + m^4+(20*(2*m).size+20)*m^3 := by
  unfold start
  nlinarith only [(budget m).2]

end GraphCounts.BitLayer.Taper
