import GraphCounts.TaperBit

/-! Executable recovery with a shrinking interpolation problem.
All interpolation is modulo two, independent of the precision. -/
namespace GraphCounts.BitLayer.Taper
open Finset

def lift (o : ℕ → ℕ) (d t : ℕ) (seed : Array ℕ) : ℕ → Array ℕ
  | 0 => seed
  | r+1 =>
    let x := atIdx (lift o d t seed r)
    let y := rowOf (live d t) (probe d t r x o)
    let z := recover 2 (offset d t r) (live d t-1) (atIdx y)
    rowOf d (fun i => update d t (beginAt d t+r) i (x i) (if i-t < live d t then atIdx z (i-t) else 0))

/-- Compute the block origin and width once per stage instead of once
per sample. The cached version is definitionally the same at each step. -/
def liftAt (o : ℕ → ℕ) (d t origin width : ℕ) (seed : Array ℕ) : ℕ → Array ℕ
  | 0 => seed
  | r+1 =>
    let x := atIdx (liftAt o d t origin width seed r)
    let N := origin + r*width
    let h := beginAt d t+r
    let y := rowOf width fun j =>
      Factored.correct (o (N+j))
        (bit (evaluate d (N+j) x) (h+Factored.shift (N+j) (col d t)))
    let z := recover 2 (N-col d t) (width-1) (atIdx y)
    rowOf d (fun i => update d t h i (x i) (if i-t < width then atIdx z (i-t) else 0))

theorem lift_eq (o : ℕ → ℕ) (d t : ℕ) (seed : Array ℕ) (r : ℕ) :
    liftAt o d t (block d t) (live d t) seed r = lift o d t seed r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [liftAt,lift,ih]
    rfl

def stages (o : ℕ → ℕ) (d : ℕ) : ℕ → Array ℕ
  | 0 => #[]
  | t+1 =>
    let x := liftAt o d t (block d t) (live d t) (stages o d t) (rounds d t)
    rowOf d (fun i => trim d t i (atIdx x i))

def rowValue (o : ℕ → ℕ) (n d : ℕ) :=
  if d = 0 then 1 else 2^(skip d-pad d)*evaluate d n (atIdx (stages o d d))

def decode (o : ℕ → ℕ) (n : ℕ) :=
  (∑ d ∈ range (n+1), rowValue o n d * 2^(n.choose 2) / 2^(n*d)) / n.factorial

theorem lift_ok {o : ℕ → ℕ} {d t : ℕ} {seed : Array ℕ} (a : t < d)
    (ok : ∀ N, required d N → o N = query N)
    (init : ∀ i < d, atIdx seed i = cell d t (beginAt d t) i) (r : ℕ) (b : r ≤ rounds d t) :
    ∀ i < d, atIdx (lift o d t seed r) i = cell d t (beginAt d t+r) i := by
  induction r with
  | zero => exact init
  | succ r ih =>
    have p := live_pos a
    let x := atIdx (lift o d t seed r)
    let y := rowOf (live d t) (probe d t r x o)
    have e (j : ℕ) (c : j ≤ live d t-1) :
        atIdx y j ≡ binEval (delta d t (beginAt d t+r)) (live d t-1) (offset d t r+j) [MOD 2] := by
      have w : j < live d t := by omega
      rw [show atIdx y j = _ from read_row _ w]
      exact probe_ok b w (ok _ ⟨d,t,r,j,le_rfl,a,b,w,rfl⟩) (ih (by omega))
    intro i hi
    rw [lift,read_row _ hi,ih (by omega) i hi,← Nat.add_assoc]
    by_cases v : i < t
    · simp [update,cell,v]
    rw [← next_cell]
    split
    · rw [recover_ok (by decide) e (i-t) (by omega)]
    · have h : beginAt d t+r < finish d t := by have := (duration d t).2; omega
      rw [quiet (show live d t ≤ i-t by omega) (by omega) h,Nat.zero_mod]

theorem stages_ok {o : ℕ → ℕ} {d : ℕ} (ok : ∀ N, required d N → o N = query N)
    (t : ℕ) (a : t ≤ d) :
    ∀ i < d, atIdx (stages o d t) i = cell d t (beginAt d t) i := by
  induction t with
  | zero =>
    intro i hi
    simp [init hi,stages,atIdx]
  | succ t ih =>
    intro i hi
    rw [stages,lift_eq,read_row _ hi,lift_ok a ok (ih (by omega)) _ le_rfl _ hi,(duration d t).2,transfer hi]

theorem row_ok {o : ℕ → ℕ} {n d : ℕ} (h : ∀ N, required n N → o N = query N)
    (a : d ≤ n) : rowValue o n d = normalized n d := by
  by_cases u : d = 0
  · subst d
    rw [rowValue,if_pos rfl,normalized_zero]
    have lo := count_lower 0
    have hi := count_upper 0
    simp at lo hi
    omega
  have g : ∀ N, required d N → o N = query N := by
    rintro N ⟨k,t,r,j,b,e,v,c,y⟩
    exact h _ ⟨k,t,r,j,b.trans a,e,v,c,y⟩
  rw [rowValue,if_neg u,scale _ _ (by omega),evaluate,evaluate]
  congr 1
  apply sum_congr rfl
  intro i hi
  rw [stages_ok g d le_rfl _ (mem_range.mp hi),cell,if_pos (mem_range.mp hi)]

theorem decode_ok {o : ℕ → ℕ} {n : ℕ} (h : ∀ N, required n N → o N = query N) :
    decode o n = a n := by
  have e : (∑ d ∈ range (n+1), rowValue o n d * 2^(n.choose 2) / 2^(n*d)) =
      n.factorial * a n := by
    rw [grouped]
    apply sum_congr rfl
    intro d hd
    rw [row_ok h (Nat.le_of_lt_succ (mem_range.mp hd)),scale_normalized,
      Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
  rw [decode,e,Nat.mul_div_cancel_left _ (Nat.factorial_pos _)]

def fromPrefix (n : ℕ) (v : Fin (firstOrder (n+1)) → Bool) :=
  decode (fun N => if h : N < firstOrder (n+1) then (v ⟨N,h⟩).toNat else 0) n

theorem taper_recovery (n : ℕ) (v : Fin (firstOrder (n+1)) → Bool)
    (h : ∀ i, required n i.val → (v i).toNat = query i.val) :
    fromPrefix n v = a n := by
  apply decode_ok
  intro N u
  rw [dif_pos (required_lt u)]
  exact h _ u

end GraphCounts.BitLayer.Taper
