import GraphCounts.LayerRows
import GraphCounts.CompactOptimal

/-! Identify the cells of allocated rows with the table's free bits.
This also proves there are no implicit holes in the length budget. -/
namespace GraphCounts.BitLayer.Compact
open Finset Triangle Taper
open scoped Classical

abbrev Cell (d : ℕ) := (p : Piece d) × Fin (len p)
abbrev Entry (d : ℕ) := (i : Fin d) × Fin (width d i.val)

variable {d i h : ℕ} {R : Block}

def Cell.strip (c : Cell d) := c.1.1
def Cell.col (c : Cell d) := c.strip.R.t+c.2.val
def Cell.altitude (c : Cell d) := c.strip.R.ticketHeight c.col c.1.2.val

theorem Cell.both (c : Cell d) :
    c.strip.R.covers c.col c.altitude ∧ c.strip.R.slot c.col c.altitude = c.1.2.val :=
  c.strip.R.complete_slot (Nat.le_add_right _ _) (Nat.add_lt_add_left c.2.isLt _) c.1.2.isLt

theorem Cell.valid (c : Cell d) : c.col < d ∧ active d c.col c.altitude := by
  have e := c.both.1
  exact ⟨(e.2.1.trans_le c.strip.R.fit).trans_eq c.strip.dim,by
    simpa only [c.strip.dim] using c.strip.ok.live e⟩

def Cell.entry (c : Cell d) : Entry d :=
  ⟨⟨c.col,c.valid.1⟩,⟨c.altitude-zeros d c.col,by
    have e := c.valid.2
    change _ < width d c.col
    unfold width
    unfold active at e
    omega⟩⟩

theorem Placed.overlap {S : Block} (r : Placed R) (s : Placed S) (e : R.d = S.d)
    (a : R.covers i h) (b : S.covers i h) : R = S := by
  apply r.unique s e
  have := a.2.2
  have := b.2.2
  rcases lt_trichotomy R.u S.u with l|l|l
  · have := r.gap _ (show S.u ∈ edges R.d by rw [e]; exact s.lo) l; omega
  · exact l
  · have := s.gap _ (show R.u ∈ edges S.d by rw [← e]; exact r.lo) l; omega

theorem Cell.ext {c b : Cell d} (a : c.col = b.col) (u : c.altitude = b.altitude) : c = b := by
  have p := c.both
  have q := b.both
  rw [a,u] at p
  have g : c.strip = b.strip := strip_ext (c.strip.ok.overlap b.strip.ok
    (c.strip.dim.trans b.strip.dim.symm) p.1 q.1)
  have e : c.1.2.val = b.1.2.val := by rw [← p.2,← q.2,g]
  unfold Cell.col at a
  rw [g] at a
  have v := Nat.add_left_cancel a
  obtain ⟨⟨s,j⟩,i⟩ := c
  obtain ⟨⟨t,k⟩,l⟩ := b
  change s = t at g
  subst t
  obtain rfl : j = k := Fin.ext e
  obtain rfl : i = l := Fin.ext v
  rfl

def cellAt (a : i < d) (b : active d i h) : Cell d :=
  let R := run a b
  let s : Strip d := ⟨R,(runs a b).1,rfl⟩
  let c := (runs a b).2
  ⟨⟨s,⟨R.slot i h,(R.slot_ok c).1⟩⟩,⟨i-R.t,by
    change i-R.t < R.w
    have : R.t ≤ i ∧ i < R.t+R.w := ⟨c.1,c.2.1⟩
    omega⟩⟩

theorem cell_eq (a : i < d) (b : active d i h) :
    (cellAt a b).col = i ∧ (cellAt a b).altitude = h := by
  have c := (runs a b).2
  have z : (cellAt a b).col = i := Nat.add_sub_of_le c.1
  refine ⟨z,?_⟩
  rw [Cell.altitude,z]
  exact ((run a b).slot_ok c).2

theorem cells (d : ℕ) : Function.Bijective (Cell.entry (d := d)) := by
  constructor
  · intro c b e
    have i : c.col = b.col := congrArg (fun p => p.1.val) e
    have h : c.altitude-zeros d c.col = b.altitude-zeros d b.col := congrArg (fun p => p.2.val) e
    have v := c.valid.2.1
    have w := b.valid.2.1
    rw [i] at h v
    exact Cell.ext i (by omega)
  · rintro ⟨i,j⟩
    let h := zeros d i + j.val
    have a : active d i h := by
      have p := j.isLt
      unfold width at p
      unfold active h
      omega
    let c := cellAt i.isLt a
    refine ⟨c,?_⟩
    obtain ⟨e,f⟩ := cell_eq i.isLt a
    have z : c.altitude-zeros d c.col = j.val := by
      change (cellAt i.isLt a).altitude-zeros d (cellAt i.isLt a).col = j.val
      rw [e,f,Nat.add_sub_cancel_left]
    have l : ∀ p : Entry d, p.1.val = i.val → p.2.val = j.val → p = ⟨i,j⟩ := by
      rintro ⟨x,y⟩ b g
      obtain rfl : x = i := Fin.ext b
      obtain rfl : y = j := Fin.ext g
      rfl
    exact l _ e z

theorem row_area (d : ℕ) : ∑ p : Piece d, len p = bits d := by
  have u := Fintype.card_congr (Equiv.ofBijective _ (cells d))
  simp only [Cell,Entry,Fintype.card_sigma,Fintype.card_fin] at u
  exact u.trans (Fin.sum_univ_eq_sum_range (width d) d)

end GraphCounts.BitLayer.Compact
