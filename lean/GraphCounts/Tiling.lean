import GraphCounts.LayerArea

/-! Consecutive placement of all cells in a large layer. -/
namespace GraphCounts.BitLayer.Compact
open Finset Taper Triangle
open scoped Classical

structure Tiling (d x : ℕ) where
  place : Piece d → ℕ
  limits : ∀ p, x ≤ place p ∧ place p + len p ≤ x + bits d
  lane : ∀ p, rule p (place p)
  apart : ∀ p q, p ≠ q → place p + len p ≤ place q ∨ place q + len q ≤ place p

variable {d x : ℕ}

theorem tile (a : 2^24 ≤ d) (x : ℕ) : Nonempty (Tiling d x) := by
  obtain ⟨F,h,e,g⟩ := allocate a x
  refine ⟨⟨F,fun p => ?_,fun p => e p (mem_univ _),fun p q => g p (mem_univ _) q (mem_univ _)⟩⟩
  simpa only [row_area] using h p (mem_univ p)

namespace Tiling
variable (A : Tiling d x)

def addr (c : Cell d) := A.place c.1 + c.2.val

theorem addr_bounds (c : Cell d) : x ≤ A.addr c ∧ A.addr c < x + bits d :=
  ⟨(A.limits _).1.trans (Nat.le_add_right _ _),
    (Nat.add_lt_add_left c.2.isLt _).trans_le (A.limits _).2⟩

theorem addr_inj : Function.Injective A.addr := by
  rintro ⟨p,i⟩ ⟨q,j⟩ e
  change A.place p+i.val = A.place q+j.val at e
  by_cases h : p = q
  · subst q
    obtain rfl : i = j := Fin.ext (Nat.add_left_cancel e)
    rfl
  have := A.apart p q h
  have := i.isLt
  have := j.isLt
  omega

def offset (c : Cell d) : Fin (bits d) :=
  ⟨A.addr c-x,by have := A.addr_bounds c; omega⟩

theorem filled : Function.Bijective A.offset := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  constructor
  · intro p q e
    have g : A.addr p-x = A.addr q-x := congrArg Fin.val e
    have := A.addr_bounds p
    have := A.addr_bounds q
    exact A.addr_inj (by omega)
  · simp only [Cell,Fintype.card_sigma,Fintype.card_fin,row_area]

theorem covers_order {N : ℕ} (l : x ≤ N) (u : N < x+bits d) :
    ∃! c, A.addr c = N := by
  obtain ⟨c,e⟩ := A.filled.surjective ⟨N-x,by omega⟩
  have f : A.addr c-x = N-x := congrArg Fin.val e
  have := A.addr_bounds c
  have t : A.addr c = N := by omega
  exact ⟨c,t,fun j g => A.addr_inj (g.trans t.symm)⟩

def rowStart (s : Strip d) (j : ℕ) :=
  if h : j < s.R.v-s.R.u then A.place ⟨s,⟨j,h⟩⟩ else 0

theorem start_ge (s : Strip d) (j : ℕ) (h : j < s.R.v-s.R.u) : x ≤ A.rowStart s j := by
  rw [rowStart,dif_pos h]
  exact (A.limits _).1

theorem lane_start (s : Strip d) (j : ℕ) (h : j < s.R.v-s.R.u) (b : j < pad d)
    (u : 64*(d+1)^2 ≤ x) :
    ∃ p, 2*d ≤ p*stride d ∧ A.rowStart s j = Compact.lane d s.R.t p := by
  have e : A.rowStart s j % stride d = col d s.R.t % stride d := by
    rw [rowStart,dif_pos h]
    exact A.lane ⟨s,⟨j,h⟩⟩ b
  have g : s.R.t < d := by have := s.R.pos; have := s.R.fit; have := s.dim; omega
  have v : col d s.R.t ≤ 2*d := by unfold col; omega
  rw [Nat.mod_eq_of_lt (col_lt g)] at e
  have t := Nat.mod_add_div (A.rowStart s j) (stride d)
  rw [e,mul_comm (stride d)] at t
  have f := A.start_ge s j h
  exact ⟨_,by nlinarith [Nat.zero_le (d^2)],t.symm⟩

theorem addr_eq (c : Cell d) : A.addr c =
    A.rowStart c.strip (c.strip.R.slot c.col c.altitude)+(c.col-c.strip.R.t) := by
  rw [c.both.2,rowStart,dif_pos (show c.1.2.val < c.strip.R.v-c.strip.R.u from c.1.2.isLt),Cell.col,Nat.add_sub_cancel_left]
  rfl

end Tiling
end GraphCounts.BitLayer.Compact
