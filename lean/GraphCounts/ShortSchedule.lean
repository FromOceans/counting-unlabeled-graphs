import GraphCounts.ShortLayer

/-! Assign disjoint intervals to the significant coefficient bits.
The selector depends only on the sampled order. -/
namespace GraphCounts.BitLayer.Short
open Finset

def length (d : ℕ) := width d * (2*d+1)

def start (d : ℕ) := 64*(d+1)^2 + ∑ i ∈ range d, length i

def offset (d h : ℕ) := start d + h*(2*d+1)
def sample (d h j : ℕ) := offset d h + j

theorem start_lo (d : ℕ) : 64*(d+1)^2 ≤ start d := Nat.le_add_right _ _

theorem start_hi (d : ℕ) : start d ≤ base d := by
  have h : (∑ i ∈ range d, length i) ≤ 2*d^4 := by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [sum_range_succ]
      refine (Nat.add_le_add ih (Nat.mul_le_mul_right _ (width_le d))).trans ?_
      unfold height
      nlinarith
  exact Nat.add_le_add_left h _

theorem next (d : ℕ) : start d + length d < start (d+1) := by
  rw [start,start,sum_range_succ,Nat.add_assoc]
  exact Nat.add_lt_add_right (by nlinarith [Nat.zero_le d]) _

theorem increasing : StrictMono start :=
  strictMono_nat_of_lt_succ (fun d => (Nat.le_add_right _ _).trans_lt (next d))

theorem interval {d h j : ℕ} (a : h < width d) (b : j ≤ 2*d) :
    start d ≤ sample d h j ∧ sample d h j < start (d+1) := by
  have e := Nat.mul_le_mul_right (2*d+1) (show h+1 ≤ width d from a)
  rw [Nat.succ_mul] at e
  have u := next d
  unfold length at u
  unfold sample offset
  omega

theorem distinct {d h j e r i : ℕ} (a : h < width d) (b : j ≤ 2*d)
    (c : r < width e) (v : i ≤ 2*e) (eq : sample d h j = sample e r i) :
    d = e ∧ h = r ∧ j = i := by
  obtain ⟨l,u⟩ := interval a b
  obtain ⟨s,t⟩ := interval c v
  have f : d = e := by
    rcases lt_trichotomy d e with g|g|g
    · exact False.elim ((not_lt_of_ge (s.trans_eq eq.symm)) (u.trans_le (increasing.monotone g)))
    · exact g
    · exact False.elim ((not_lt_of_ge (l.trans_eq eq)) (t.trans_le (increasing.monotone g)))
  subst e
  apply BitLayer.distinct (a.trans_le (width_le _)) b (c.trans_le (width_le _)) v
  unfold sample offset at eq
  unfold order origin
  omega

def index (N : ℕ) :=
  ∑ d ∈ range (N+1), if start d ≤ N ∧ N < start (d+1) then
    cut N d + (skip d + (N-start d)/(2*d+1)) else 0

noncomputable def query (N : ℕ) := bit (N.factorial * GraphCounts.a N) (index N)

theorem index_eq {d h j : ℕ} (a : h < width d) (b : j ≤ 2*d) :
    index (sample d h j) = cut (sample d h j) d + (skip d + h) := by
  let N := sample d h j
  obtain ⟨lo,hi⟩ := interval a b
  unfold index
  rw [sum_eq_single_of_mem d (mem_range.mpr (Nat.lt_succ_of_le ((increasing.id_le d).trans lo)))]
  · rw [if_pos ⟨lo,hi⟩]
    have e : N - start d = j+(2*d+1)*h := by unfold N sample offset; rw [Nat.mul_comm h]; omega
    rw [e,Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt (by omega),Nat.zero_add]
  · intro e _ ne
    apply if_neg
    rintro ⟨u,v⟩
    rcases lt_or_gt_of_ne ne with g|g
    · exact (not_lt_of_ge ((increasing.monotone g).trans lo)) v
    · exact (not_lt_of_ge ((increasing.monotone g).trans u)) hi

theorem query_eq {d h j : ℕ} (hd : 1 ≤ d) (a : h < width d) (b : j ≤ 2*d) :
    query (sample d h j) = bit (binEval (reduced d) (2*d) (offset d h+j)) h := by
  rw [query,index_eq a b]
  have z : sample d h j ≤ order d h j :=
    Nat.add_le_add_right (Nat.add_le_add_right (start_hi d) _) _
  exact shifted hd ((start_lo d).trans (interval a b).1)
    ((Nat.succ_le_succ z).trans (order_width hd (a.trans_le (width_le d)) b)) a

end GraphCounts.BitLayer.Short
