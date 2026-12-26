import GraphCounts.CompactGraph

/-! An executable lower-triangular solver. Rows whose pivot digits
are already known are replaced by identity rows. -/
namespace GraphCounts.BitLayer.Compact
open Finset Factored

def partialSum (x : ℕ → ℕ) (j : ℕ) :=
  ∑ i ∈ range j, Nat.fast_choose j i * x i

def solve (w : ℕ) (rhs : ℕ → ℕ → ℕ) : ℕ → Array ℕ
  | 0 => #[]
  | j+1 =>
    let x := atIdx (solve w rhs j)
    let z := rhs j (partialSum x j)
    rowOf w (fun i => if i = j then z else x i)

theorem solve_ok {w : ℕ} {f : ℕ → ℕ} {rhs : ℕ → ℕ → ℕ}
    (e : ∀ j < w, rhs j (partialSum f j) = f j) (r : ℕ) (b : r ≤ w) :
    ∀ i < r, atIdx (solve w rhs r) i = f i := by
  induction r with
  | zero => intro i hi; omega
  | succ r ih =>
    intro i hi
    have g : partialSum (atIdx (solve w rhs r)) r = partialSum f r :=
      sum_congr rfl (fun j hj => by rw [ih (by omega) j (mem_range.mp hj)])
    rw [solve,read_row _ (by omega),g,e r b]
    split
    · subst i; rfl
    · exact ih (by omega) i (by omega)

theorem reduce_row {j d w p : ℕ} (f : ℕ → ℕ) (a : j < w) (b : w ≤ d) :
    binEval f (w-1) (j+p*Triangle.stride d) ≡ partialSum f j + f j [MOD 2] := by
  rw [binEval,show w-1+1 = w by omega,partialSum,← Nat.choose_eq_fast_choose]
  apply Nat.ModEq.trans (b := ∑ i ∈ range w, j.choose i * f i)
  · apply sum_cong
    intro i hi
    exact (Triangle.translate ((show i ≤ 2*d by omega).trans_lt (Nat.lt_size_self _)) _ p).mul_right _
  have q : (∑ i ∈ range (j+1), j.choose i * f i) = ∑ i ∈ range w, j.choose i * f i := by
    apply sum_subset (range_mono a)
    intro i _ ne
    rw [Nat.choose_eq_zero_of_lt (by simp only [mem_range] at ne; omega),zero_mul]
  rw [← q,sum_range_succ,Nat.choose_self,one_mul]

namespace Block
open Taper Triangle

variable (R : Block)
def Reports (x : ℕ → ℕ) (o : ℕ → ℕ → ℕ) :=
  ∀ i h, R.covers i h → o i h = bit (evaluate R.d (R.order i h) x) (R.height i h)

def raw (o : ℕ → ℕ → ℕ) (y : ℕ → ℕ) (z j : ℕ) :=
  let i := R.t+j
  let h := z+R.adj i-pad R.d
  correct (o i h) (bit (evaluate R.d (R.order i h) y) (R.height i h))

def rhs (o : ℕ → ℕ → ℕ) (seed y : ℕ → ℕ) (z j v : ℕ) :=
  let i := R.t+j
  if z+R.adj i < R.u+pad R.d then bit (seed i) (z+R.adj i)
  else correct (R.raw o y z j) v

def digits (o : ℕ → ℕ → ℕ) (seed y : ℕ → ℕ) (z : ℕ) :=
  if z < R.u+pad R.d then solve R.w (R.rhs o seed y z) R.w
  else
    let a := rowOf R.w (R.raw o y z)
    BitLayer.recover 2 (R.origin z-col R.d R.t) (R.w-1) (atIdx a)

variable {x y seed : ℕ → ℕ} {o : ℕ → ℕ → ℕ} {z j : ℕ}

theorem raw_ok (a : R.u ≤ z) (b : z < R.v) (l : R.u+pad R.d ≤ R.v)
    (g : R.Reports x o) (q : Quiet R.d R.t R.w z x)
    (e : ∀ i < R.d, y i = residue R.d R.t z x i) (c : j < R.w)
    (u : R.u+pad R.d ≤ z+R.adj (R.t+j)) :
    R.raw o y z j ≡ binEval (digit R.d R.t z x) (R.w-1)
      (R.order (R.t+j) (z+R.adj (R.t+j)-pad R.d)-col R.d R.t) [MOD 2] := by
  let h := z+R.adj (R.t+j)-pad R.d
  have p := R.adj_le (i := R.t+j) (by omega) (by have := R.fit; omega)
  have f : R.covers (R.t+j) h := by unfold covers h; omega
  have m : R.skew (R.t+j) h = z := by unfold skew h; omega
  let N := R.order (R.t+j) h
  have v : R.height (R.t+j) h = z+shift N (col R.d R.t) := by
    rw [height,if_pos ⟨l,by omega⟩,m]
  have t : evaluate R.d N y = evaluate R.d N (residue R.d R.t z x) :=
    sum_congr rfl (fun i hi => by rw [e _ (mem_range.mp hi)])
  have w := corrected_bit (predict (show R.t < R.d by have := R.pos; have := R.fit; omega)
    (R.large.trans (R.bounds f).1) z x)
  rw [truncate R.pos R.fit q,← t] at w
  unfold raw
  dsimp only
  rw [g _ _ f,v]
  exact w

theorem digits_ok (a : R.u ≤ z) (b : z < R.v) (l : R.u+pad R.d ≤ R.v)
    (g : R.Reports x o) (q : Quiet R.d R.t R.w z x)
    (e : ∀ i < R.d, y i = residue R.d R.t z x i)
    (s : ∀ i < R.d, seed i = x i % 2^(R.u+pad R.d)) (c : j < R.w) :
    atIdx (R.digits o seed y z) j = digit R.d R.t z x j := by
  rw [digits]
  split
  · rename_i f
    refine solve_ok (f := digit R.d R.t z x) ?_ _ le_rfl j c
    intro k hk
    have r : R.t+k < R.d := by have := R.fit; omega
    rw [rhs]
    split
    · rename_i h
      rw [s _ r,low_bit _ h]
      rfl
    · rename_i h
      have v := R.raw_ok a b l g q e hk (le_of_not_gt h)
      let i := R.t+k
      let u := z+R.adj i-pad R.d
      have m : R.skew i u = z := by unfold skew u i; omega
      have w : R.order i u-col R.d R.t = k+(R.pg+(z-R.u))*stride R.d := by
        rw [order,if_neg (by omega),m,if_pos f,lane]
        unfold i col
        omega
      rw [w] at v
      have t := v.trans (reduce_row _ hk (by have := R.fit; omega))
      unfold Nat.ModEq at t
      have p : digit R.d R.t z x k < 2 := Nat.mod_lt _ (by decide)
      unfold correct
      omega
  · rename_i f
    have r (k : ℕ) (hk : k ≤ R.w-1) :
        atIdx (rowOf R.w (R.raw o y z)) k ≡
          binEval (digit R.d R.t z x) (R.w-1) (R.origin z-col R.d R.t+k) [MOD 2] := by
      rw [read_row _ (by omega)]
      have v := R.raw_ok a b l g q e (by omega : k < R.w) (by omega)
      let i := R.t+k
      let u := z+R.adj i-pad R.d
      have m : R.skew i u = z := by unfold skew u; omega
      have w : R.order i u-col R.d R.t = R.origin z-col R.d R.t+k := by
        rw [order,if_neg (by omega),m,if_neg f,if_pos b]
        have p : 2*R.d ≤ R.origin z := R.large.trans (Nat.le_add_right _ _)
        have := R.fit
        unfold i col
        omega
      rw [w] at v
      exact v
    exact (recover_ok (by decide) r j (by omega)).trans (Nat.mod_eq_of_lt
      (show digit R.d R.t z x j < 2 from Nat.mod_lt _ (by decide)))

end Block
end GraphCounts.BitLayer.Compact
