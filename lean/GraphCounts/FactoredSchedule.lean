import GraphCounts.LayerQuotient

/-! A layer of deficit d requires only d evaluations per round.
The physical order is d+1 above the argument of the quotient. -/
namespace GraphCounts.BitLayer.Factored
open Finset

def length (d : ℕ) := rounds d * d
def start (d : ℕ) := 64*(d+1)^2 + ∑ i ∈ range d, length i
def offset (d h : ℕ) := start d + h*d - (d+1)
def sample (d h j : ℕ) := start d + h*d + j
def position (n d h : ℕ) := cut n d + (d.choose 2 + (shift n (d+1) + h))

theorem start_lo (d : ℕ) : 64*(d+1)^2 ≤ start d := Nat.le_add_right _ _

theorem shorter (d : ℕ) : length d ≤ Short.length d := by
  have b : d ≤ Short.width d := by have := (Short.width_bounds d).1; omega
  unfold length rounds Short.length
  nlinarith [Nat.mul_le_mul_right d b]

theorem start_hi (d : ℕ) : start d ≤ base d :=
  (Nat.add_le_add_left (sum_le_sum (s := range d) (fun i _ => shorter i)) _).trans (Short.start_hi d)

theorem rounds_le (d : ℕ) : rounds d ≤ height d := by
  have v : d ≤ skip d := by rw [skip,Nat.choose_succ_succ,Nat.choose_one_right]; omega
  have h : Short.cap d ≤ height d := min_le_left _ _
  have := Short.skip_lt d
  unfold rounds Short.width
  omega

theorem next (d : ℕ) : start d + length d < start (d+1) := by
  rw [start,start,sum_range_succ,Nat.add_assoc]
  exact Nat.add_lt_add_right (by nlinarith [Nat.zero_le d]) _

theorem increasing : StrictMono start :=
  strictMono_nat_of_lt_succ (fun d => (Nat.le_add_right _ _).trans_lt (next d))

theorem interval {d h j : ℕ} (a : h < rounds d) (b : j < d) :
    start d ≤ sample d h j ∧ sample d h j < start (d+1) := by
  have e := Nat.mul_le_mul_right d (show h+1 ≤ rounds d from a)
  rw [Nat.succ_mul] at e
  have u := next d
  unfold length at u
  unfold sample
  omega

theorem offset_eq (d h j : ℕ) : sample d h j - (d+1) = offset d h + j := by
  have l : d+1 ≤ start d := by nlinarith [start_lo d]
  unfold sample offset
  omega

theorem distinct {d h j e r i : ℕ} (a : h < rounds d) (b : j < d)
    (c : r < rounds e) (v : i < e) (eq : sample d h j = sample e r i) :
    d = e ∧ h = r ∧ j = i := by
  obtain ⟨l,u⟩ := interval a b
  obtain ⟨s,t⟩ := interval c v
  have f : d = e := by
    rcases lt_trichotomy d e with g|g|g
    · exact False.elim ((not_lt_of_ge (s.trans_eq eq.symm)) (u.trans_le (increasing.monotone g)))
    · exact g
    · exact False.elim ((not_lt_of_ge (l.trans_eq eq)) (t.trans_le (increasing.monotone g)))
  subst e
  unfold sample at eq
  have y : h = r := by
    rcases lt_trichotomy h r with z|z|z
    · have g := Nat.mul_le_mul_right d (show h+1 ≤ r from z)
      rw [Nat.succ_mul] at g
      omega
    · exact z
    · have g := Nat.mul_le_mul_right d (show r+1 ≤ h from z)
      rw [Nat.succ_mul] at g
      omega
  subst r
  exact ⟨rfl,rfl,by omega⟩

def index (N : ℕ) :=
  ∑ d ∈ range (N+1), if start d ≤ N ∧ N < start (d+1) then
    position N d ((N-start d)/d) else 0

noncomputable def query (N : ℕ) := bit (N.factorial * GraphCounts.a N) (index N)

theorem index_eq {d h j : ℕ} (a : h < rounds d) (b : j < d) :
    index (sample d h j) = position (sample d h j) d h := by
  let N := sample d h j
  obtain ⟨lo,hi⟩ := interval a b
  unfold index
  rw [sum_eq_single_of_mem d (mem_range.mpr (Nat.lt_succ_of_le ((increasing.id_le d).trans lo)))]
  · rw [if_pos ⟨lo,hi⟩]
    have e : N - start d = j+d*h := by unfold N sample; rw [Nat.mul_comm h]; omega
    rw [e,Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt b,Nat.zero_add]
  · intro e _ ne
    apply if_neg
    rintro ⟨u,v⟩
    rcases lt_or_gt_of_ne ne with g|g
    · exact (not_lt_of_ge ((increasing.monotone g).trans lo)) v
    · exact (not_lt_of_ge ((increasing.monotone g).trans u)) hi

end GraphCounts.BitLayer.Factored
