import GraphCounts.CompactLift

/-! Complete the upper boundary and return the residues at the next
endpoint. -/
namespace GraphCounts.BitLayer.Compact.Block
open Finset Taper Triangle
variable (R : Block) {x seed saved : ℕ → ℕ} {o : ℕ → ℕ → ℕ}

def closeRow (o : ℕ → ℕ → ℕ) (saved : ℕ → ℕ) (h : ℕ) (prev : Array ℕ) : ℕ → Array ℕ
  | 0 => prev
  | i+1 =>
    let y := atIdx (closeRow o saved h prev i)
    let z := y i + 2^h * R.lastDigit o saved y h i
    rowOf R.d (fun j => if j = i then z else y j)

def closeRun (o : ℕ → ℕ → ℕ) (saved : ℕ → ℕ) : ℕ → Array ℕ
  | 0 => rowOf R.d (fun i => saved i % 2^R.mid)
  | r+1 => R.closeRow o saved (R.mid+r) (closeRun o saved r) R.d

def execute (o : ℕ → ℕ → ℕ) (seed : ℕ → ℕ) :=
  R.closeRun o (atIdx (R.cache o seed)) (R.v+pad R.d-R.mid)

theorem closeRow_ok {prev : Array ℕ} {h : ℕ} (a : Bounded R.d x) (m : Placed R)
    (g : R.Reports x o) (s : ∀ j < R.d, saved j = x j % 2^R.depth j)
    (u : R.mid ≤ h) (v : h < R.v+pad R.d)
    (e : ∀ j < R.d, atIdx prev j = x j % 2^h) (i : ℕ) (b : i ≤ R.d) :
    ∀ j < R.d, atIdx (R.closeRow o saved h prev i) j = known x i h j := by
  induction i with
  | zero => simpa [closeRow,known] using e
  | succ i ih =>
    have r := ih (by omega)
    intro j hj
    rw [closeRow,read_row _ hj,R.lastDigit_ok g a m s r b u v]
    by_cases p : j = i
    · subst j
      rw [if_pos rfl,r i b,known,known,if_neg (by omega),if_pos (by omega),join_bit]
    · rw [if_neg p,r j hj,known,known]
      simp only [show (j < i+1) = (j < i) by apply propext; omega]

theorem closeRun_ok (a : Bounded R.d x) (m : Placed R) (g : R.Reports x o)
    (s : ∀ j < R.d, saved j = x j % 2^R.depth j)
    (r : ℕ) (b : R.mid+r ≤ R.v+pad R.d) :
    ∀ i < R.d, atIdx (R.closeRun o saved r) i = x i % 2^(R.mid+r) := by
  induction r with
  | zero =>
    intro i hi
    rw [closeRun,read_row _ hi,s i hi,Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (R.mid_le i)),
      Nat.add_zero]
  | succ r ih =>
    intro i hi
    rw [closeRun,R.closeRow_ok a m g s (by omega) (by omega) (ih (by omega)) _ le_rfl i hi,
      known,if_pos hi,← add_assoc]

theorem execute_ok (a : Bounded R.d x) (m : Placed R) (g : R.Reports x o)
    (s : ∀ i < R.d, seed i = x i % 2^(R.u+pad R.d)) :
    ∀ i < R.d, atIdx (R.execute o seed) i = x i % 2^(R.v+pad R.d) := by
  have e : R.mid ≤ R.v+pad R.d := by unfold mid; have := R.rise; omega
  intro i hi
  rw [execute,R.closeRun_ok a m g (R.cache_ok g a m s) _ (by omega) i hi,Nat.add_sub_of_le e]

end GraphCounts.BitLayer.Compact.Block
