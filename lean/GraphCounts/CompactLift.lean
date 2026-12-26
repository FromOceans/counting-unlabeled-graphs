import GraphCounts.CompactPascal

/-! The executable loops for a single run. The staggered pass returns
a row of residues. The final triangular sweeps use those residues as
a cache, reading only the complementary tickets. -/
namespace GraphCounts.BitLayer.Compact.Block
open Finset Taper Factored Triangle

variable (R : Block) {x seed : ℕ → ℕ} {o : ℕ → ℕ → ℕ}

def stagger (o : ℕ → ℕ → ℕ) (seed : ℕ → ℕ) : ℕ → Array ℕ
  | 0 => rowOf R.d (residue R.d R.t R.u seed)
  | r+1 =>
    let y := atIdx (stagger o seed r)
    let z := R.u+r
    let v := R.digits o seed y z
    rowOf R.d (fun i => update R.d R.t z i (y i)
      (if i-R.t < R.w then atIdx v (i-R.t) else 0))

theorem stagger_ok (l : R.u+pad R.d ≤ R.v) (g : R.Reports x o)
    (a : Bounded R.d x) (m : Placed R) (s : ∀ i < R.d, seed i = x i % 2^(R.u+pad R.d))
    (r : ℕ) (b : R.u+r ≤ R.v) :
    ∀ i < R.d, atIdx (R.stagger o seed r) i = residue R.d R.t (R.u+r) x i := by
  induction r with
  | zero =>
    intro i hi
    rw [Nat.add_zero,stagger,read_row _ hi,residue,residue,s i hi]
    by_cases e : i < R.t
    · have u := Nat.pow_le_pow_right (by decide : 0 < 2)
        (Nat.add_le_add_right (m.left e) (pad R.d))
      rw [if_pos e,if_pos e,Nat.mod_eq_of_lt ((a i hi).2.trans_le u)]
    · rw [if_neg e,if_neg e,Nat.mod_mod_of_dvd _
        (Nat.pow_dvd_pow 2 (prec_le hi (by omega) R.u))]
  | succ r ih =>
    have y := ih (by omega)
    have z := (R.quiet (by omega : R.u+r < R.v) (x := x) (y := x)
      ⟨fun _ _ => rfl,fun i u v =>
        let t := dvd_trans (Nat.pow_dvd_pow 2 (Nat.add_le_add_right (m.right u v) (pad R.d))) (a i v).1
        ⟨t,t⟩⟩).1
    intro i hi
    rw [stagger,read_row _ hi,y i hi,← add_assoc,update]
    by_cases u : i < R.t
    · simp only [u,residue,if_true]
    rw [if_neg u,residue,residue,if_neg u,if_neg u]
    have h : (if i-R.t < R.w then atIdx (R.digits o seed
        (atIdx (R.stagger o seed r)) (R.u+r)) (i-R.t) else 0) =
        digit R.d R.t (R.u+r) x (i-R.t) := by
      split
      · exact R.digits_ok (by omega) (by omega) l g z y s (by assumption)
      · exact (z _ (by omega) (by omega)).symm
    rw [h,digit,Nat.add_sub_of_le (by omega),join_bit]
    rw [show prec R.d R.t (R.u+r+1) i = prec R.d R.t (R.u+r) i+1 by unfold prec; omega]

def mid := max (R.u+pad R.d) R.v
def cache (o : ℕ → ℕ → ℕ) (seed : ℕ → ℕ) :=
  if R.u+pad R.d ≤ R.v then R.stagger o seed (R.v-R.u) else rowOf R.d seed

def depth (i : ℕ) :=
  if R.u+pad R.d ≤ R.v then R.v+R.adj i else R.u+pad R.d

theorem cache_ok (g : R.Reports x o) (a : Bounded R.d x) (m : Placed R)
    (s : ∀ i < R.d, seed i = x i % 2^(R.u+pad R.d)) (i : ℕ) (hi : i < R.d) :
    atIdx (R.cache o seed) i = x i % 2^R.depth i := by
  unfold cache depth
  split
  · rename_i l
    have u := R.rise
    rw [R.stagger_ok l g a m s _ (by omega) i hi,Nat.add_sub_of_le u.le,residue]
    split
    · rename_i e
      have t := m.left e
      have p := Nat.pow_le_pow_right (by decide : 0 < 2)
        (show top R.d i+pad R.d ≤ R.v+R.adj i by omega)
      exact (Nat.mod_eq_of_lt ((a i hi).2.trans_le p)).symm
    · rfl
  · rw [read_row _ hi,s i hi]

theorem mid_le (i : ℕ) : R.mid ≤ R.depth i := by
  unfold mid depth
  split <;> omega

def lastDigit (o : ℕ → ℕ → ℕ) (saved y : ℕ → ℕ) (h i : ℕ) :=
  if i < R.t ∨ R.t+R.w ≤ i then 0
  else if h < R.depth i then bit (saved i) h
  else
    let u := h-pad R.d
    correct (o i u) (bit (evaluate R.d (R.order i u) y) h)

theorem lastDigit_ok {saved y : ℕ → ℕ} {i h : ℕ} (g : R.Reports x o)
    (a : Bounded R.d x) (m : Placed R)
    (s : ∀ j < R.d, saved j = x j % 2^R.depth j)
    (e : ∀ j < R.d, y j = known x i h j)
    (hi : i < R.d) (u : R.mid ≤ h) (v : h < R.v+pad R.d) :
    R.lastDigit o saved y h i = bit (x i) h := by
  unfold mid at u
  rw [lastDigit]
  split
  · rename_i b
    rcases b with b|b
    · have l := m.left b
      have p := Nat.pow_le_pow_right (by decide : 0 < 2)
        (show top R.d i+pad R.d ≤ h by omega)
      rw [bit,Nat.div_eq_of_lt ((a i hi).2.trans_le p)]
    · have p := dvd_trans (Nat.pow_dvd_pow 2 (Nat.add_le_add_right (m.right b hi) (pad R.d)))
        (a i hi).1
      rw [← low_bit _ v,Nat.mod_eq_zero_of_dvd p]
      simp [bit]
  rename_i b
  split
  · rename_i c
    rw [s i hi,low_bit _ c]
  rename_i c
  have f : R.covers i (h-pad R.d) := by unfold covers; omega
  have p := R.adj_le (i := i) (by omega) hi
  have z : R.skew i (h-pad R.d) = h-R.adj i := by unfold skew; omega
  unfold depth at c
  have w : R.height i (h-pad R.d) = h := by
    rw [height,if_neg (by split at c <;> omega)]
    omega
  have n : ∃ page, R.order i (h-pad R.d) = col R.d i + page*stride R.d := by
    refine ⟨R.pg+R.edge i (h-pad R.d),?_⟩
    rw [route,if_neg (by unfold central; split at c <;> omega)]
    rfl
  obtain ⟨t,nt⟩ := n
  have r : evaluate R.d (R.order i (h-pad R.d)) y =
      evaluate R.d (R.order i (h-pad R.d)) (known x i h) :=
    sum_congr rfl (fun j hj => by rw [e j (mem_range.mp hj)])
  dsimp only
  rw [g _ _ f,w,r,nt]
  have l := pivot hi t h x
  unfold Nat.ModEq correct bit at l
  simp only [Nat.mod_mod] at l
  exact l

end GraphCounts.BitLayer.Compact.Block
