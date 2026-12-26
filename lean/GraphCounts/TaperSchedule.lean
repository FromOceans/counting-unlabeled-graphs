import GraphCounts.SwapBudget

/-! Allocate one disjoint interval for each stage. The selector
uses only the physical order, even when the active width changes. -/
namespace GraphCounts.BitLayer.Taper
open Finset

def block (d t : ℕ) := firstOrder d + ∑ i ∈ range t, rounds d i * live d i
def sample (d t r j : ℕ) := block d t + r*live d t + j
def offset (d t r : ℕ) := block d t + r*live d t - col d t
def position (N d t h : ℕ) := cut N d + ((skip d - pad d) + (h+Factored.shift N (col d t)))
def index (N : ℕ) :=
  ∑ d ∈ range (N+1), ∑ t ∈ range d, if block d t ≤ N ∧ N < block d (t+1) then
    position N d t (beginAt d t + (N-block d t)/live d t) else 0

noncomputable def query (N : ℕ) := bit (N.factorial * GraphCounts.a N) (index N)

def required (n N : ℕ) :=
  ∃ d t r j, d ≤ n ∧ t < d ∧ r < rounds d t ∧ j < live d t ∧ N = sample d t r j

theorem block_step (d t : ℕ) : block d (t+1) = block d t + rounds d t * live d t := by
  rw [block,block,sum_range_succ,add_assoc]

theorem mono (d : ℕ) : Monotone (block d) := by
  apply monotone_nat_of_le_succ
  intro t
  rw [block_step]
  exact Nat.le_add_right _ _

theorem next (d : ℕ) : block d d < firstOrder (d+1) := by
  change firstOrder d + cost d < firstOrder (d+1)
  rw [firstOrder,firstOrder,probes,probes,sum_range_succ,add_assoc]
  exact Nat.add_lt_add_right (by nlinarith [Nat.zero_le d]) _

theorem increasing : StrictMono firstOrder :=
  strictMono_nat_of_lt_succ (fun d => (Nat.le_add_right _ _).trans_lt (next d))

theorem band {N d t : ℕ} (a : t < d) (e : block d t ≤ N ∧ N < block d (t+1)) :
    firstOrder d ≤ N ∧ N < firstOrder (d+1) :=
  ⟨(Nat.le_add_right _ _).trans e.1,(e.2.trans_le (mono d a)).trans (next d)⟩

theorem interval {d t r j : ℕ} (b : r < rounds d t) (c : j < live d t) :
    block d t ≤ sample d t r j ∧ sample d t r j < block d (t+1) := by
  have u := Nat.mul_le_mul_right (live d t) (show r+1 ≤ rounds d t from b)
  rw [Nat.succ_mul] at u
  rw [block_step]
  unfold sample
  omega

theorem required_lt {n N : ℕ} (u : required n N) : N < firstOrder (n+1) := by
  obtain ⟨d,t,r,j,p,a,b,c,rfl⟩ := u
  exact (band a (interval b c)).2.trans_le (increasing.monotone (Nat.succ_le_succ p))

theorem unique {N d t e s : ℕ} (a : t < d) (v : s < e)
    (b : block d t ≤ N ∧ N < block d (t+1)) (c : block e s ≤ N ∧ N < block e (s+1)) :
    d = e ∧ t = s := by
  obtain ⟨l,u⟩ := band a b
  obtain ⟨p,q⟩ := band v c
  have f : d = e := by
    rcases lt_trichotomy d e with g|g|g
    · exact False.elim ((not_lt_of_ge ((increasing.monotone g).trans p)) u)
    · exact g
    · exact False.elim ((not_lt_of_ge ((increasing.monotone g).trans l)) q)
  subst e
  refine ⟨rfl,?_⟩
  rcases lt_trichotomy t s with g|g|g
  · exact False.elim ((not_lt_of_ge ((mono d g).trans c.1)) b.2)
  · exact g
  · exact False.elim ((not_lt_of_ge ((mono d g).trans b.1)) c.2)

theorem unpack {d t r j : ℕ} (c : j < live d t) :
    (sample d t r j - block d t)/live d t = r := by
  have e : sample d t r j - block d t = j+live d t*r := by unfold sample; rw [Nat.mul_comm r]; omega
  rw [e,Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt c,Nat.zero_add]

theorem distinct {d t r j e s k i : ℕ} (b : r < rounds d t) (c : j < live d t)
    (v : k < rounds e s) (w : i < live e s) (eq : sample d t r j = sample e s k i) :
    d = e ∧ t = s ∧ r = k ∧ j = i := by
  have u := interval b c
  rw [eq] at u
  have := live_le d t
  have := live_le e s
  obtain ⟨rfl,rfl⟩ := unique (by omega) (by omega) u (interval v w)
  have f := unpack (r := r) c
  rw [eq,unpack w] at f
  subst k
  exact ⟨rfl,rfl,rfl,Nat.add_left_cancel eq⟩

theorem index_eq {d t r j : ℕ} (b : r < rounds d t) (c : j < live d t) :
    index (sample d t r j) = position (sample d t r j) d t (beginAt d t+r) := by
  have a : t < d := by have := live_le d t; omega
  have e := interval b c
  have l := (increasing.id_le d).trans (band a e).1
  unfold index
  rw [sum_eq_single_of_mem d (mem_range.mpr (Nat.lt_succ_of_le l))]
  · rw [sum_eq_single_of_mem t (mem_range.mpr a)]
    · rw [if_pos e,unpack c]
    · intro s hs ne
      exact if_neg (fun f => ne (unique (mem_range.mp hs) a f e).2)
  · intro k _ ne
    apply sum_eq_zero
    intro s hs
    exact if_neg (fun f => ne (unique (mem_range.mp hs) a f e).1)

end GraphCounts.BitLayer.Taper
