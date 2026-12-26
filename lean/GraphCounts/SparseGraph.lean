import GraphCounts.SparseBound

/-! The bound is used only in the proof. The decoder and schedule need
neither real arithmetic nor access to any bit after the last useful row. -/
namespace GraphCounts.BitLayer.Sparse
open Finset
variable {D t start : ℕ} {S : Finset (Fin (D+1))}

theorem empty_ask {n : ℕ} (e : remain S t start n = ⊥) :
    ask (mask t S) t start n = none := by
  let g := basis (List.finRange (D+1)) (diagonal t (mask t S)) (rows D t start) n
  let f := rows D t start n
  change (pick (List.finRange (D+1)) g f).map Prod.fst = none
  cases a : pick (List.finRange (D+1)) g f with
  | none => rfl
  | some jp =>
    obtain ⟨j,p⟩ := jp
    have u := (picked List.mem_finRange a).1.nz
    have v := generated g p
    change span g = ⊥ at e
    rw [e,AddSubgroup.mem_bot] at v
    exact (u (by rw [v,map_zero])).elim

theorem request_lt (large : D < start) (hw : 1 ≤ S.card) {i : ℕ} {j : Fin t}
    (a : ask (mask t S) t start i = some j) : i < extent S t start := by
  by_contra! h
  rw [empty_ask (later (bound_done S t large hw) h)] at a
  contradiction

theorem reads_count (S : Finset (Fin (D+1))) (t start n : ℕ) :
    reads (List.finRange (D+1)) (diagonal t (mask t S)) (rows D t start) n =
      ((range n).filter fun i => (ask (mask t S) t start i).isSome).card := by
  unfold reads
  simp [ask,request,cost,sum_boole]

theorem exact_schedule (S : Finset (Fin (D+1))) (t : ℕ) (large : D < start)
    (hw : 1 ≤ S.card) :
    ((range (extent S t start)).filter fun i => (ask (mask t S) t start i).isSome).card =
      t*S.card ∧
    ∀ i, extent S t start ≤ i → ask (mask t S) t start i = none := by
  rw [← reads_count]
  exact ⟨bound_reads _ _ large hw,fun i hi => empty_ask (later (bound_done S t large hw) hi)⟩

theorem graph_rectangle {d u : ℕ} {S : Finset (Fin (2*d+1))} {x r : ℕ → ℕ}
    (hd : 1 ≤ d) (hw : 1 ≤ S.card) (hl : 64*(d+1)^2 ≤ start)
    (hu : start+extent S t start ≤ 2^(5*(d+1))) (hh : skip d + (u+t) ≤ start)
    (h : ∀ k : Fin (2*d+1), x k.val % 2^(u+mask t S k) =
      Short.reduced d k.val % 2^(u+mask t S k))
    (hr : ∀ i < extent S t start, ∀ j, ask (mask t S) t start i = some j →
      r i = bit ((start+i).factorial * GraphCounts.a (start+i))
        (cut (start+i) d + (skip d + (u+j.val)))) (k : Fin (2*d+1)) :
    restore (mask t S) u t start x r k = Short.reduced d k.val % 2^(u+t) := by
  apply restore_ok (mask_le t S) h _ k
  intro i _ j a
  have lt := request_lt (by nlinarith : 2*d < start) hw a
  exact (hr i lt j a).trans (isolated hd (by omega) (by omega) (by omega))

end GraphCounts.BitLayer.Sparse
