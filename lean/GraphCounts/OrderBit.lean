import GraphCounts.QuarticSchedule

/-! One position per order. The position is computed without the graph
count and is independent of the target input and the other answers. -/
namespace GraphCounts.BitLayer
open Finset

def select (N : ℕ) := ∑ d ∈ range (N+1),
  if base d ≤ N ∧ N < base (d+1) then cut N d + (N-base d)/(2*d+1) else 0

noncomputable def probe (N : ℕ) := bit (N.factorial * a N) (select N)

theorem select_eq {d h j : ℕ} (a : h < height d) (b : j ≤ 2*d) :
    select (order d h j) = position d h j := by
  let N := order d h j
  have lo : base d ≤ N := by unfold N order origin; omega
  have hi : N < base (d+1) := before_next a b
  unfold select
  rw [sum_eq_single_of_mem d (mem_range.mpr (Nat.lt_succ_of_le ((base_mono.id_le d).trans lo)))]
  · rw [if_pos ⟨lo,hi⟩,position]
    have e : N - base d = j+(2*d+1)*h := by unfold N order origin; rw [Nat.mul_comm h]; omega
    change cut N d + (N-base d)/(2*d+1) = _
    rw [e,Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt (by omega),Nat.zero_add]
  · intro e _ ne
    apply if_neg
    rintro ⟨u,v⟩
    rcases lt_or_gt_of_ne ne with g|g
    · exact (not_lt_of_ge ((base_mono.monotone g).trans lo)) v
    · exact (not_lt_of_ge ((base_mono.monotone g).trans u)) hi

theorem low_bit {r h : ℕ} (u : ℕ) (hr : h < r) :
    bit (u % 2^r) h = bit u h := by
  have e : bit (u % 2^r) h = ((u % 2^r) % 2^(h+1))/2^h := by
    rw [pow_succ,Nat.mod_mul_right_div_self]; rfl
  rw [e,Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hr),pow_succ,Nat.mod_mul_right_div_self]
  rfl

theorem sample_wide {n d : ℕ} (hd : 1 ≤ d)
    (hn : 64*(d+1)^2 ≤ n) (hu : n+1 ≤ 2^(5*(d+1))) :
    (n.factorial * a n / 2 ^ cut n d) % 2^n = normalized n d := by
  rw [read_layer_wide (estimates n (by nlinarith)) hd hn hu]
  have hk : n*d ≤ n.choose 2 := by
    have h := Nat.mul_le_mul_left n (show 2*d+1 ≤ n by nlinarith)
    nlinarith [two_choose n]
  apply sum_congr rfl
  intro p hp
  unfold normWeight cut
  rw [(mem_filter.mp hp).2]
  congr 1
  omega

theorem probe_eq {d h j : ℕ} (hd : 1 ≤ d) (a : h < height d) (b : j ≤ 2*d) :
    probe (order d h j) = bit (binEval (coeff d) (2*d) (origin d h+j)) h := by
  have u : 64*(d+1)^2 ≤ order d h j := by unfold order origin base; omega
  have v : h < order d h j := by unfold height at a; nlinarith
  rw [probe,select_eq a b,position,← expansion,← order,← sample_wide hd u (order_width hd a b),
    low_bit _ v]
  unfold bit
  rw [Nat.div_div_eq_div_mul,pow_add]

end GraphCounts.BitLayer
