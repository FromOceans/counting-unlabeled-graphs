import GraphCounts.TriangleGraph
import GraphCounts.ExtremalWindow

/-! Skip any subset of triangular observations whose coefficient
digits are determined by their known low bits. The decoder remains executable. -/
namespace GraphCounts.BitLayer.Extremal
open Finset Triangle
open Taper (col evaluate)

abbrev Mask := ℕ → ℕ → ℕ → Option (ℕ → ℕ)
variable (M : Mask)

def Matches (d : ℕ) (v o : ℕ → ℕ) :=
  ∀ i < d, ∀ h, active d i h →
    match M d i h with
    | some y => y (v i % 2^h) = bit (v i) h
    | none => o (sample d i h) = bit (evaluate d (sample d i h) v) h

def digit (d i h : ℕ) (x o : ℕ → ℕ) :=
  if active d i h then
    match M d i h with
    | some y => y (x i)
    | none => readDigit d i h x o
  else 0

theorem digit_ok {d i : ℕ} {v o x : ℕ → ℕ} (b : i < d) (h : ℕ)
    (f : Fits d v) (g : Matches M d v o) (w : ∀ j < d, x j = known v i h j) :
    digit M d i h x o = bit (v i) h := by
  have t := Triangle.digit_ok b h f (agrees_source d v) w
  by_cases a : active d i h
  · have u := g i b h a
    rw [digit,if_pos a]
    cases e : M d i h with
    | some y =>
      rw [e] at u
      change y (x i) = _
      rw [w i b,known,if_neg (lt_irrefl i)]
      exact u
    | none =>
      rw [e] at u
      change o _ = _ at u
      change readDigit _ _ _ _ _ = _
      rw [readDigit,if_pos a] at t ⊢
      simp only [u,agrees_source d v i b h a] at t ⊢
      exact t
  · rw [digit,if_neg a]
    rwa [readDigit,if_neg a] at t

def sweep (d h : ℕ) (o : ℕ → ℕ) (seed : Array ℕ) : ℕ → Array ℕ
  | 0 => seed
  | i+1 =>
    let x := atIdx (sweep d h o seed i)
    let y := x i + 2^h * digit M d i h x o
    rowOf d fun j => if j = i then y else x j

def recoverRows (d : ℕ) (o : ℕ → ℕ) : ℕ → Array ℕ
  | 0 => #[]
  | h+1 => sweep M d h o (recoverRows d o h) d

theorem sweep_ok {d h : ℕ} {o v : ℕ → ℕ} (f : Fits d v) (g : Matches M d v o)
    {seed : Array ℕ} (e : ∀ j < d, atIdx seed j = v j % 2^h) (i : ℕ) (a : i ≤ d) :
    ∀ j < d, atIdx (sweep M d h o seed i) j = known v i h j := by
  induction i with
  | zero => simpa [sweep,known] using e
  | succ i ih =>
    have r := ih (by omega)
    intro j hj
    rw [sweep,read_row _ hj,digit_ok M a h f g r]
    by_cases u : j = i
    · subst j
      rw [if_pos rfl,r i a,known,known,if_neg (by omega),if_pos (by omega),join_bit]
    · rw [if_neg u,r j hj,known,known]
      simp only [show (j < i+1) = (j < i) by apply propext; omega]

theorem rows_ok {d : ℕ} {o v : ℕ → ℕ} (f : Fits d v) (g : Matches M d v o) (h : ℕ) :
    ∀ i < d, atIdx (recoverRows M d o h) i = v i % 2^h := by
  induction h with
  | zero => simp [recoverRows,atIdx,Nat.mod_one]
  | succ h ih =>
    intro i hi
    rw [recoverRows,sweep_ok M f g ih d le_rfl i hi,known,if_pos hi]

def row (d : ℕ) (o : ℕ → ℕ) := recoverRows M d o (top d (d-1))

theorem row_ok {d i : ℕ} {o v : ℕ → ℕ} (f : Fits d v) (g : Matches M d v o) (b : i < d) :
    atIdx (row M d o) i = v i := by
  have u : top d i ≤ top d (d-1) := sharp_last b
  rw [row,rows_ok M f g _ _ b,Nat.mod_eq_of_lt ((f i b).2.trans_le (Nat.pow_le_pow_right (by decide) u))]

def rowValue (o : ℕ → ℕ) (n d : ℕ) :=
  if d = 0 then 1 else 2^skip d * evaluate d n (atIdx (row M d o))

def decode (o : ℕ → ℕ) (n : ℕ) :=
  (∑ d ∈ range (n+1), rowValue M o n d * 2^(n.choose 2) / 2^(n*d)) / n.factorial

theorem layer_ok {o : ℕ → ℕ} {n d : ℕ} (h : ∀ d ≤ n, Matches M d (graphRow d) o)
    (a : d ≤ n) : rowValue M o n d = normalized n d := by
  by_cases u : d = 0
  · subst d
    rw [rowValue,if_pos rfl,normalized_zero]
    have lo := count_lower 0
    have hi := count_upper 0
    simp at lo hi
    omega
  rw [rowValue,if_neg u,scale (by omega),evaluate,evaluate]
  congr 1
  apply sum_congr rfl
  intro i hi
  rw [row_ok M (v := graphRow d) (fits_graph d) (h d a) (mem_range.mp hi)]

theorem decode_ok {o : ℕ → ℕ} {n : ℕ} (h : ∀ d ≤ n, Matches M d (graphRow d) o) :
    decode M o n = a n := by
  have e : (∑ d ∈ range (n+1), rowValue M o n d * 2^(n.choose 2) / 2^(n*d)) =
      n.factorial * a n := by
    rw [grouped]
    apply sum_congr rfl
    intro d hd
    rw [layer_ok M h (Nat.le_of_lt_succ (mem_range.mp hd)),scale_normalized,
      Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
  rw [decode,e,Nat.mul_div_cancel_left _ (Nat.factorial_pos _)]

end GraphCounts.BitLayer.Extremal
