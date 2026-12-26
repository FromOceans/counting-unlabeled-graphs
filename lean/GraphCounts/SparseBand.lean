import GraphCounts.SparsePlan

namespace GraphCounts.BitLayer.Sparse.Frame
open Finset

variable {F : Frame} {D d u t start : ℕ} {x c r : ℕ → ℕ}

def pass (F : Frame) (D u t start : ℕ) (x r : ℕ → ℕ) (k : ℕ) : ℕ :=
  let S := F.active D u (u+t)
  if e : k < D+1 then
    if (⟨k,e⟩ : Fin (D+1)) ∈ S then
      F.finishAt (u+t) k (restore (mask t S) u t start x (fun i => r (start+i)) ⟨k,e⟩)
    else x k
  else 0

theorem pass_ok (hd : 1 ≤ d) (hl : 64*(d+1)^2 ≤ start)
    (hu : start+slots (F.active (2*d) u (u+t)) t start ≤ 2^(5*(d+1)))
    (hh : skip d + (u+t) ≤ start) (s : F.Sound (2*d) (Short.reduced d))
    (z : F.Clean (2*d) u (u+t)) (h : F.Tracks (2*d) u x (Short.reduced d))
    (hr : (onePlan (F.active (2*d) u (u+t)) d u t start).Replies r) :
    F.Tracks (2*d) (u+t) (F.pass (2*d) u t start x r) (Short.reduced d) := by
  intro k hk
  have kt := Nat.lt_succ_of_le hk
  simp only [pass,dif_pos kt]
  split
  · next e =>
    apply finish_ok s hk
    have a : F.lo k ≤ u := (mem_filter.mp e).2.1
    rw [max_eq_left (show F.lo k ≤ u+t by omega)]
    have b := restore_ok (mask_le _ _) (ready z h) (r := fun i => r (start+i))
      (one_sample hd hl hu hh hr) ⟨k,kt⟩
    rw [b]
    exact Nat.mod_modEq _ _
  · next e => exact inactive_ok z h e

def demand (F : Frame) (D u : ℕ) := ∑ i : Fin (D+1), (min u (F.hi i.val) - F.lo i.val)

theorem demand_step (h : F.Clean D u (u+t)) :
    F.demand D (u+t) = F.demand D u + t*(F.active D u (u+t)).card := by
  have e (i : Fin (D+1)) :
      min (u+t) (F.hi i.val) - F.lo i.val = min u (F.hi i.val) - F.lo i.val +
        (if i ∈ F.active D u (u+t) then t else 0) := by
    have := h.2 i.val (Nat.le_of_lt_succ i.isLt)
    simp only [active,mem_filter,mem_univ,true_and]
    split <;> omega
  simp_rw [demand,e]
  rw [sum_add_distrib,← sum_filter,sum_const]
  simp [mul_comm]

theorem tracks_final (h : F.Tracks D u x c) (full : ∀ k ≤ D, F.hi k ≤ u) :
    ∀ k ≤ D, x k = c k :=
  fun k hk => (h _ hk).2 ((full k hk).trans (le_max_left _ _))

end GraphCounts.BitLayer.Sparse.Frame
