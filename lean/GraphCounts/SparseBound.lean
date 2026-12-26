import GraphCounts.SparseCutoff

namespace GraphCounts.BitLayer.Sparse
open Finset Real

variable {D t start : ℕ} {S : Finset (Fin (D+1))}

noncomputable def slack (w t B : ℕ) : ℕ :=
  ⌈2*Real.sqrt ((t:ℝ)*(B+1)*Real.log (2*w))⌉₊

theorem slack_sq {w : ℕ} (hw : 1 ≤ w) (t B : ℕ) :
    4*(t:ℝ)*(B+1)*log (2*w) ≤ (slack w t B : ℝ)^2 := by
  have u : 0 ≤ log (2*w : ℝ) := le_trans (by norm_num) (log_width hw)
  let z := (t:ℝ)*(B+1)*log (2*w)
  have p : 0 ≤ z := by unfold z; positivity
  have e := pow_le_pow_left₀ (by positivity : 0 ≤ 2*Real.sqrt z) (Nat.le_ceil _) 2
  rw [mul_pow,sq_sqrt p] at e
  change _ ≤ (⌈2*Real.sqrt z⌉₊:ℝ)^2
  apply le_trans _ e
  unfold z
  exact le_of_eq (by ring)

noncomputable def extent (S : Finset (Fin (D+1))) (t start : ℕ) :=
  min (t*(D+1)) (t*S.card + slack S.card t (lossBound S t start)*(D+1))

theorem later {n m : ℕ} (e : remain S t start n = ⊥) (h : n ≤ m) :
    remain S t start m = ⊥ := by
  have u : remain S t start m ≤ remain S t start n := nested _ _ _ h
  exact le_bot_iff.mp (e ▸ u : remain S t start m ≤ ⊥)

theorem bound_done (S : Finset (Fin (D+1))) (t : ℕ) (large : D < start) (hw : 1 ≤ S.card) :
    remain S t start (extent S t start) = ⊥ := by
  have base : remain S t start (t*(D+1)) = ⊥ :=
    complete List.mem_finRange _ start _ le_rfl
  let k := slack S.card t (lossBound S t start)
  unfold extent
  rcases le_total (t*(D+1)) (t*S.card+k*(D+1)) with h|h
  · rw [min_eq_left h]
    exact base
  rw [min_eq_right h]
  by_cases hk : t ≤ k
  · exact later base ((Nat.mul_le_mul_right _ hk).trans (Nat.le_add_left _ _))
  obtain ⟨r,hr,u,v⟩ := analytic_cutoff hw (by omega : 0 < t) (by omega : k ≤ t)
    (slack_sq hw t (lossBound S t start))
  have e := (rectangle_finish large hw hr u (Nat.sub_le _ _) v).1
  rw [window,Nat.sub_sub_self (by omega : k ≤ t)] at e
  exact e

theorem bound_reads (S : Finset (Fin (D+1))) (t : ℕ) (large : D < start) (hw : 1 ≤ S.card) :
    reads (List.finRange (D+1)) (diagonal t (mask t S)) (rows D t start) (extent S t start) =
      t*S.card :=
  rectangle_cost (bound_done S t large hw)

theorem bound_decode (large : D < start) (hw : 1 ≤ S.card) (z : ℕ → RingAt t)
    {x y : Vec D t} (h : y-x ∈ span (diagonal t (mask t S))) (r : ℕ → Fin t → ℕ)
    (hr : ∀ i < extent S t start, ∀ j, ask (mask t S) t start i = some j →
      r i j = bit (rows D t start i y + z i).val j.val) :
    decode (List.finRange (D+1)) (diagonal t (mask t S)) (rows D t start)
      z x r (extent S t start) = y := by
  rw [depends _ _ _ _ _ _ _ _ hr]
  have e := scan_ok _ (rows D t start) List.mem_finRange z h (extent S t start)
  have u := bound_done S t large hw
  unfold remain at u
  rw [u,AddSubgroup.mem_bot,sub_eq_zero] at e
  exact e.symm

end GraphCounts.BitLayer.Sparse
