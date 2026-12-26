import GraphCounts.FactoredBudget

/-! Compute the binomial valuation by counting successful divisibility
tests. The loop only scans the binary length of the order. -/
namespace GraphCounts.BitLayer.Factored
open While While.Params Binary Mark.Joint Finset
variable {X : Type} {C : Params X} {d n h j : X → ℕ}

theorem shift_small (v : C.Small n) (a : C.Small d) :
    C.Small (fun z => shift (n z) (d z)) := by
  have k := Short.size_small v
  have t := Large.shift (index_small k).succ
  have w := (Backsolve.choose_large v a).weaken k
  unfold shift
  apply count_below k (fun z i => 2^(i+1) ∣ Nat.fast_choose (n z) (d z))
  apply ((w.mod t).le (Large.const _ 0)).congr
  intro z
  rw [← Nat.choose_eq_fast_choose,Nat.dvd_iff_mod_eq_zero,Nat.le_zero]

theorem rounds_small (a : C.Small d) : C.Small (fun z => rounds (d z)) :=
  (Short.width_small a).add a

theorem start_small (a : C.Small d) : C.Small (fun z => start (d z)) := by
  apply Large.small _ (a.poly base_poly) (fun z => start_hi _)
  have k := index_small a
  have t := While.Params.sum a (fun _ i => length i) (((rounds_small k).mul k).large)
  exact (a.poly ((NatPolynomial.const 64).mul (NatPolynomial.var.add (.const 1)).square)).large.add t

theorem offset_small (a : C.Small d) (b : C.Small h) :
    C.Small (fun z => offset (d z) (h z)) :=
  ((start_small a).add (b.mul a)).sub a.succ

theorem sample_small (a : C.Small d) (b : C.Small h) (u : C.Small j) :
    C.Small (fun z => sample (d z) (h z) (j z)) :=
  ((start_small a).add (b.mul a)).add u

theorem index_bound (N : ℕ) :
    index N ≤ (N+1)*(N*N + (N*N + (N.size + N))) := by
  unfold index
  apply le_trans (b := ∑ _ ∈ range (N+1), (N*N + (N*N + (N.size + N))))
  · apply sum_le_sum
    intro d hd
    have u : d ≤ N := Nat.le_of_lt_succ (mem_range.mp hd)
    split
    · have s : shift N (d+1) ≤ N.size := (card_filter_le _ _).trans_eq (card_range _)
      exact Nat.add_le_add ((Nat.sub_le _ _).trans (Mark.choose_bits le_rfl))
        (Nat.add_le_add (Mark.choose_bits u)
          (Nat.add_le_add s ((Nat.div_le_self _ _).trans (Nat.sub_le _ _))))
    · exact Nat.zero_le _
  · simp

theorem index_small_order (v : C.Small n) : C.Small (fun z => index (n z)) := by
  have p := v.mul v
  apply Large.small _ (v.succ.mul (p.add (p.add ((Short.size_small v).add v)))) (fun _ => index_bound _)
  unfold index
  apply While.Params.sum v.succ
  have i := index_small v.succ
  have t := v.weaken v.succ
  have b := start_small i
  have u := (b.le t).and (t.lt (start_small i.succ))
  exact u.choose (((t.pairs.sub (t.mul i)).add
    (i.pairs.add ((shift_small t i.succ).add ((t.sub b).div i)))).large) (Large.const _ 0)

theorem selector_tape : TapePoly (fun n => Call.unary (index n)) :=
  (to_stack (index_small_order (root_poly .var))).tape

end GraphCounts.BitLayer.Factored
