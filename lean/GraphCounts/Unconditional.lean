import GraphCounts.Support
import GraphCounts.Stable
import GraphCounts.Extract

/-! From actual fixed-edge counts to the binary layer of the graph count. -/
namespace GraphCounts
noncomputable section
open Finset

theorem estimates (n : ℕ) (hn : 0 < n) : Estimates n := by
  refine ⟨fun i => support_count n i hn, ?_, ?_, ?_⟩
  · intro p
    have hh := sum_le_sum (s := (univ : Finset (Cyc p)))
      (fun q _ => (fixed_arithmetic q.val).1)
    simp only [sum_add_distrib, ← mul_sum, avg_edges, avg_moved, sum_const, card_univ,
      smul_eq_mul] at hh
    unfold cut
    apply Nat.sub_le_iff_le_add.mpr
    apply Nat.le_of_mul_le_mul_right _ (Fintype.card_pos (α := Cyc p))
    nlinarith only [hh]
  · intro p
    have aux (q : Cyc p) : (stable q.val).card + n * (moved q.val).card ≤
        n.choose 2 + (2*deficit p + 2) * (moved q.val).card := by
      have hs := (card_le_card (moved_sub p q)).trans (support_le p)
      nlinarith only [(fixed_arithmetic q.val).2.1, Nat.mul_le_mul_right (moved q.val).card hs]
    have hh := sum_le_sum (s := (univ : Finset (Cyc p))) (fun q _ => aux q)
    simp only [sum_add_distrib, ← mul_sum, avg_edges, avg_moved, sum_const, card_univ,
      smul_eq_mul] at hh
    apply Nat.le_of_mul_le_mul_right _ (Fintype.card_pos (α := Cyc p))
    nlinarith only [hh]
  · intro p
    have hh := sum_le_sum (s := (univ : Finset (Cyc p)))
      (fun q _ => (fixed_arithmetic q.val).2.2)
    simp only [sum_add_distrib, ← mul_sum, avg_edges, avg_moved, sum_const, card_univ,
      smul_eq_mul] at hh
    apply Nat.le_of_mul_le_mul_right _ (Fintype.card_pos (α := Cyc p))
    nlinarith only [hh]

theorem read_layer {n d : ℕ} (hd : 1 ≤ d) (hn : 64*(d+1)^2 ≤ n)
    (hu : n ≤ 64*(d+1)^2 + 2*d) :
    (n.factorial * a n / 2 ^ cut n d) % 2^n = digit n d :=
  read_layer_of_estimates (estimates n (by nlinarith)) hd hn hu

end
end GraphCounts
