import GraphCounts.SparseLayout

namespace GraphCounts.BitLayer.Sparse.Frame
open Finset

structure Valid (F : Frame) (d start h : ℕ) (p : Layout) : Prop where
  lower : start ≤ p.stop
  upper : p.stop ≤ start+h*(2*d+1)
  fits : p.plan.Fits start p.stop
  count : p.plan.orders.card = F.demand (2*d) h
  correct : 1 ≤ d → 64*(d+1)^2 ≤ start → p.stop ≤ 2^(5*(d+1)) →
    skip d + h ≤ start → F.Sound (2*d) (Short.reduced d) →
    ∀ r, p.plan.Replies r → F.Tracks (2*d) h (p.output r) (Short.reduced d)

variable {F : Frame} {d start u t : ℕ} {p : Layout}

theorem extend_valid (a : F.Valid d start u p) (z : F.Clean (2*d) u (u+t)) :
    F.Valid d start (u+t) (F.extend d u t p) := by
  let S := F.active (2*d) u (u+t)
  have f := one_fits S d u t p.stop
  have l := a.lower
  constructor
  · exact l.trans (Nat.le_add_right _ _)
  · simp only [extend,add_mul,← add_assoc]
    exact Nat.add_le_add a.upper (slots_le _ _ _)
  · exact Plan.fits_join a.fits f l (Nat.le_add_right _ _)
  · exact (Plan.join_card a.fits f).trans
      ((congrArg₂ (· + ·) a.count (sample_card S t p.stop)).trans (demand_step z).symm)
  · intro hd hl hu hh s r hr
    obtain ⟨h,k⟩ := Plan.join_replies a.fits f hr
    have e := a.correct hd hl ((Nat.le_add_right _ _).trans hu) (by omega) s r h
    exact pass_ok hd (hl.trans l) hu (hh.trans l) s z e k

theorem layout_valid (F : Frame) (d start h : ℕ) :
    F.Valid d start h (F.layout d start h) := by
  induction h using Nat.strong_induction_on with
  | h h ih =>
    cases h with
    | zero =>
      rw [layout]
      constructor
      · exact le_rfl
      · exact Nat.le_add_right _ _
      · simp [Plan.Fits,Plan.empty]
      · simp [Plan.empty,demand]
      · exact fun _ _ _ _ s _ _ => initial_ok s
    | succ h =>
      let u := F.prior (2*d) (h+1)
      have e := F.prior_lt (2*d) h
      have a : u+(h+1-u) = h+1 := Nat.add_sub_of_le e.le
      have z : F.Clean (2*d) u (u+(h+1-u)) := by rw [a]; exact prior_clean _ _ _
      have v := extend_valid (ih u e) z
      rw [a] at v
      rw [layout]
      exact v

theorem layer_ok {r : ℕ → ℕ} (hd : 1 ≤ d) (hl : 64*(d+1)^2 ≤ start)
    (hu : (F.layout d start (F.top (2*d))).stop ≤ 2^(5*(d+1)))
    (hh : skip d + F.top (2*d) ≤ start) (s : F.Sound (2*d) (Short.reduced d))
    (hr : (F.layout d start (F.top (2*d))).plan.Replies r) :
    ∀ k ≤ 2*d, (F.layout d start (F.top (2*d))).output r k = Short.reduced d k :=
  tracks_final ((layout_valid _ _ _ _).correct hd hl hu hh s r hr) (le_top _ _)

end GraphCounts.BitLayer.Sparse.Frame
