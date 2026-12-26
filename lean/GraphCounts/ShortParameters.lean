import GraphCounts.ShortBudget
import GraphCounts.BacksolveMachine
import GraphCounts.UnaryBitComplete
import GraphCounts.WordScale

/-! Compute the shorter schedule in unary. Binary length is measured
on the actual output word of the integer conversion. -/
namespace GraphCounts.BitLayer.Short
open While While.Params Binary Mark.Joint Finset
variable {X : Type} {C : Params X} {d n h : X → ℕ}

theorem size_small (a : C.Small d) : C.Small (fun z => (d z).size) := by
  simpa only [Nat.size_eq_bits_len] using (Easy.width a.large)

theorem width_small (a : C.Small d) : C.Small (fun z => width (d z)) := by
  have k := (Small.const C 2).mul a
  have r := ((a.poly NatPolynomial.var.square).add k).add ((size_small k).mul k)
  have y := a.poly height_poly
  have u : C.Small (fun z => cap (d z)) := by
    convert y.sub (y.sub r.succ) using 1
    funext z
    unfold cap
    omega
  exact u.sub a.succ.pairs

theorem start_small (a : C.Small d) : C.Small (fun z => start (d z)) := by
  apply Large.small _ (a.poly base_poly) (fun z => start_hi _)
  have k := index_small a
  have t := While.Params.sum a (fun _ i => length i)
    (((width_small k).mul (k.poly span_poly)).large)
  exact (a.poly ((NatPolynomial.const 64).mul (NatPolynomial.var.add (.const 1)).square)).large.add t

theorem offset_small (a : C.Small d) (b : C.Small h) : C.Small (fun z => offset (d z) (h z)) :=
  (start_small a).add (b.mul (a.poly span_poly))

theorem index_bound (N : ℕ) :
    index N ≤ (N+1)*(N*N + ((N+1)*(N+1) + N)) := by
  unfold index
  apply le_trans (b := ∑ _ ∈ range (N+1), (N*N + ((N+1)*(N+1) + N)))
  · apply sum_le_sum
    intro d hd
    have u : d+1 ≤ N+1 := mem_range.mp hd
    split
    · exact Nat.add_le_add ((Nat.sub_le _ _).trans (Mark.choose_bits le_rfl))
        (Nat.add_le_add (Mark.choose_bits u) ((Nat.div_le_self _ _).trans (Nat.sub_le _ _)))
    · exact Nat.zero_le _
  · simp

theorem index_small_order (v : C.Small n) : C.Small (fun z => index (n z)) := by
  apply Large.small _ (v.succ.mul ((v.mul v).add ((v.succ.mul v.succ).add v)))
    (fun _ => index_bound _)
  unfold index
  apply While.Params.sum v.succ
  have i := index_small v.succ
  have t := v.weaken v.succ
  have b := start_small i
  have r := (b.le t).and (t.lt (start_small i.succ))
  exact r.choose (((t.pairs.sub (t.mul i)).add
    (i.succ.pairs.add ((t.sub b).div (i.poly span_poly)))).large) (Large.const _ 0)

theorem selector_tape : TapePoly (fun n => Call.unary (index n)) :=
  (to_stack (index_small_order (root_poly .var))).tape

end GraphCounts.BitLayer.Short
