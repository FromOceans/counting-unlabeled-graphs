import GraphCounts.CompactSweep

/-! Recurse from the top down over runs, then execute their decoders
in increasing height. Empty planes need no work. -/
namespace GraphCounts.BitLayer.Compact
open Finset Taper Triangle

def liveSet (d h : ℕ) := (range d).filter (fun i => active d i h)

def pick {d h : ℕ} (b : (liveSet d h).Nonempty) :=
  let a := mem_filter.mp (min'_mem _ b)
  run (mem_range.mp a.1) a.2

theorem pick_ok {d h : ℕ} (b : (liveSet d h).Nonempty) :
    Placed (pick b) ∧ (pick b).u ≤ h ∧ h < (pick b).v := by
  have a := mem_filter.mp (min'_mem _ b)
  have r := runs (mem_range.mp a.1) a.2
  exact ⟨r.1,r.2.2.2⟩

def stages (d : ℕ) (o : ℕ → ℕ → ℕ) : ℕ → ℕ → Array ℕ
  | 0, _ => #[]
  | _+1, 0 => #[]
  | r+1, h+1 =>
    if b : (liveSet d h).Nonempty then
      let R := pick b
      let seed := stages d o r R.u
      let result := R.execute o (atIdx seed)
      rowOf d (fun i => atIdx result i % 2^(h+1+pad d))
    else stages d o r h

variable {d : ℕ} {o : ℕ → ℕ → ℕ} {x : ℕ → ℕ}

theorem empty_step {h i : ℕ} (a : Bounded d x) (b : ¬(liveSet d h).Nonempty) (c : i < d) :
    x i % 2^(h+pad d) = x i % 2^(h+1+pad d) := by
  by_cases u : h < zeros d i
  · have v := (a i c).1
    rw [Nat.mod_eq_zero_of_dvd (dvd_trans
      (Nat.pow_dvd_pow 2 (by omega : h+pad d ≤ zeros d i+pad d)) v),
      Nat.mod_eq_zero_of_dvd (dvd_trans
      (Nat.pow_dvd_pow 2 (by omega : h+1+pad d ≤ zeros d i+pad d)) v)]
  · have z : top d i ≤ h := le_of_not_gt fun e => b ⟨i,mem_filter.mpr
      ⟨mem_range.mpr c,le_of_not_gt u,e⟩⟩
    have v := (a i c).2
    rw [Nat.mod_eq_of_lt (v.trans_le (Nat.pow_le_pow_right (by decide) (by omega))),
      Nat.mod_eq_of_lt (v.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))]

theorem stages_ok (a : Bounded d x)
    (g : ∀ R : Block, Placed R → R.d = d → R.Reports x o)
    (r h : ℕ) (l : h ≤ r) :
    ∀ i < d, atIdx (stages d o r h) i = x i % 2^(h+pad d) := by
  have z (i : ℕ) (b : i < d) : atIdx #[] i = x i % 2^(0+pad d) := by
    rw [Nat.mod_eq_zero_of_dvd (dvd_trans
      (Nat.pow_dvd_pow 2 (by omega : 0+pad d ≤ zeros d i+pad d)) (a i b).1)]
    simp [atIdx]
  induction r generalizing h with
  | zero =>
    obtain rfl : h = 0 := by omega
    exact z
  | succ r ih =>
    cases h with
    | zero => exact z
    | succ h =>
      intro i hi
      rw [stages]
      split
      · rename_i b
        obtain ⟨m,u,v⟩ := pick_ok b
        have e := (pick b).execute_ok a m (g _ m rfl) (ih (pick b).u (by omega)) i hi
        rw [read_row _ hi,e]
        exact Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _
          (Nat.add_le_add_right (show h+1 ≤ (pick b).v from v) (pad d)))
      · rename_i b
        rw [ih h (by omega) i hi,empty_step a b hi]

def row (d : ℕ) (o : ℕ → ℕ → ℕ) :=
  let h := top d (d-1)
  stages d o h h

theorem row_ok (a : Bounded d x)
    (g : ∀ R : Block, Placed R → R.d = d → R.Reports x o) (i : ℕ) (hi : i < d) :
    atIdx (row d o) i = x i := by
  have z : top d i ≤ top d (d-1) := sharp_last hi
  rw [row,stages_ok a g _ _ le_rfl i hi,Nat.mod_eq_of_lt ((a i hi).2.trans_le
    (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right z (pad d))))]

end GraphCounts.BitLayer.Compact
