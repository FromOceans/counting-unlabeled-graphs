import GraphCounts.TriangleSchedule

/-! Each unknown binary digit needs exactly one observation.
The low digits are recovered in increasing support order within
each bit plane. The schedule does not depend on the answers. -/
namespace GraphCounts.BitLayer.Triangle
open Finset
open Taper (col evaluate zeros)

def Agrees (d : ℕ) (v o : ℕ → ℕ) :=
  ∀ i < d, ∀ h, active d i h → o (sample d i h) = bit (evaluate d (sample d i h) v) h

def readDigit (d i h : ℕ) (x o : ℕ → ℕ) :=
  if active d i h then
    let N := sample d i h
    Factored.correct (o N) (bit (evaluate d N x) h)
  else 0

theorem digit_ok {d i : ℕ} {v o x : ℕ → ℕ} (b : i < d) (h : ℕ)
    (f : Fits d v) (g : Agrees d v o) (w : ∀ j < d, x j = known v i h j) :
    readDigit d i h x o = bit (v i) h := by
  rw [readDigit]
  split
  · rename_i a
    have e : evaluate d (sample d i h) x = evaluate d (sample d i h) (known v i h) :=
      sum_congr rfl (fun j hj => by rw [w _ (mem_range.mp hj)])
    dsimp only
    rw [g i b h a,e]
    have u := pivot b (page d+h) h v
    unfold Nat.ModEq Factored.correct bit at u
    simp only [Nat.mod_mod] at u
    exact u
  · rename_i a
    obtain ⟨l,r⟩ := f i b
    by_cases k : h < zeros d i
    · have e := dvd_trans (Nat.pow_dvd_pow 2 (show h+1 ≤ zeros d i from k)) l
      rw [← low_bit _ (Nat.lt_succ_self _),Nat.mod_eq_zero_of_dvd e]
      simp [bit]
    · have e : top d i ≤ h := by unfold active at a; omega
      rw [bit,Nat.div_eq_of_lt (r.trans_le (Nat.pow_le_pow_right (by decide) e))]

def sweep (d h : ℕ) (o : ℕ → ℕ) (seed : Array ℕ) : ℕ → Array ℕ
  | 0 => seed
  | i+1 =>
    let x := atIdx (sweep d h o seed i)
    let y := x i + 2^h * readDigit d i h x o
    rowOf d fun j => if j = i then y else x j

def recoverRows (d : ℕ) (o : ℕ → ℕ) : ℕ → Array ℕ
  | 0 => #[]
  | h+1 => sweep d h o (recoverRows d o h) d

theorem sweep_ok {d h : ℕ} {o v : ℕ → ℕ} (f : Fits d v) (g : Agrees d v o)
    {seed : Array ℕ} (e : ∀ j < d, atIdx seed j = v j % 2^h) (i : ℕ) (a : i ≤ d) :
    ∀ j < d, atIdx (sweep d h o seed i) j = known v i h j := by
  induction i with
  | zero => simpa [sweep,known] using e
  | succ i ih =>
    have r := ih (by omega)
    intro j hj
    rw [sweep,read_row _ hj,digit_ok a h f g r]
    by_cases u : j = i
    · subst j
      rw [if_pos rfl,r i a,known,known,if_neg (by omega),if_pos (by omega),join_bit]
    · rw [if_neg u,r j hj,known,known]
      simp only [show (j < i+1) = (j < i) by apply propext; omega]

theorem rows_ok {d : ℕ} {o v : ℕ → ℕ} (f : Fits d v) (g : Agrees d v o) (h : ℕ) :
    ∀ i < d, atIdx (recoverRows d o h) i = v i % 2^h := by
  induction h with
  | zero => simp [recoverRows,atIdx,Nat.mod_one]
  | succ h ih =>
    intro i hi
    rw [recoverRows,sweep_ok f g ih d le_rfl i hi,known,if_pos hi]

def row (d : ℕ) (o : ℕ → ℕ) := recoverRows d o (top d (d-1))

theorem row_ok {d i : ℕ} {o v : ℕ → ℕ} (f : Fits d v) (g : Agrees d v o) (b : i < d) :
    atIdx (row d o) i = v i := by
  have u : top d i ≤ top d (d-1) := by
    simp only [top,Taper.beginAt,Nat.succ_ne_zero,if_false]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _
  rw [row,rows_ok f g _ _ b,Nat.mod_eq_of_lt ((f i b).2.trans_le (Nat.pow_le_pow_right (by decide) u))]

end GraphCounts.BitLayer.Triangle
