import GraphCounts.FillGap
import GraphCounts.CompactOrders

/-! Pairing opening row r with closing row p-1-r leaves exactly
one ticket at every support in the reserved row. -/
namespace GraphCounts.BitLayer.Compact
open Triangle Taper

theorem eventually_large {d : ℕ} (b : 2^24 ≤ d) : 10000 ≤ d ∧ 500000*pad d ≤ d := by
  have p : 2^pad d ≤ 2*d := by
    have v := Nat.size_pos.mpr (show 0 < 2*d by omega)
    exact Nat.le_of_not_gt fun u => by
      have := Nat.size_le.mpr u
      unfold pad at this
      omega
  have g (k : ℕ) (a : 25 ≤ k) : 1000000*k ≤ 2^k := by
    induction k, a using Nat.le_induction with
    | base => decide
    | succ k h ih => rw [pow_succ]; omega
  refine ⟨by omega,?_⟩
  by_cases u : 25 ≤ pad d
  · have := g _ u; omega
  · omega

namespace Block
variable (R : Block) {i h j : ℕ}

/-- Tag each position by its column and by a row within its run.
Rows 0,...,p-1 are the paired boundaries. Interior rows follow. -/
def slot (i h : ℕ) :=
  if R.v < R.u+pad R.d then h-R.u
  else if R.skew i h < R.v then R.skew i h-R.u else R.v-1-h

def ticketHeight (i j : ℕ) :=
  if R.v < R.u+pad R.d then R.u+j
  else if j+R.adj i < pad R.d then R.v-1-j
  else R.u+j+R.adj i-pad R.d

theorem slot_ok (a : R.covers i h) :
    R.slot i h < R.v-R.u ∧ R.ticketHeight i (R.slot i h) = h := by
  have e := R.adj_le a.1 (a.2.1.trans_le R.fit)
  unfold covers at a
  unfold ticketHeight slot skew
  split_ifs <;> omega

theorem complete_slot (a : R.t ≤ i) (b : i < R.t+R.w) (c : j < R.v-R.u) :
    R.covers i (R.ticketHeight i j) ∧ R.slot i (R.ticketHeight i j) = j := by
  have e := R.adj_le a (b.trans_le R.fit)
  unfold covers slot skew ticketHeight
  split_ifs <;> omega

theorem bulk_iff (a : R.covers i h) : R.central i h ↔ pad R.d ≤ R.slot i h := by
  have e := R.adj_le a.1 (a.2.1.trans_le R.fit)
  unfold covers at a
  unfold central slot skew
  split_ifs <;> omega

theorem paired (a : R.t ≤ i) (b : i < R.t+R.w)
    (l : j < pad R.d) (g : R.u+pad R.d ≤ R.v) :
    (j+R.adj i < pad R.d ∧ R.ticketHeight i j + j + 1 = R.v ∧
      R.v ≤ R.skew i (R.ticketHeight i j)) ∨
    (pad R.d ≤ j+R.adj i ∧ R.skew i (R.ticketHeight i j) = R.u+j) := by
  have e := R.adj_le a (b.trans_le R.fit)
  unfold skew ticketHeight
  split_ifs <;> omega

end Block
end GraphCounts.BitLayer.Compact
