import GraphCounts.TriangleBudget

/-! Uniform computation of all orders and bit positions in the
triangular scheme. The maximum order and the query count are distinct. -/
namespace GraphCounts.BitLayer.Triangle
open While While.Params Binary Mark.Joint Finset

theorem base_poly : NatPolynomial baseOrder :=
  ((NatPolynomial.const 64).mul (NatPolynomial.var.add (.const 1)).square).add
    ((NatPolynomial.const 3).mul (NatPolynomial.var.pow 4))

variable {X : Type} {C : Params X} {d n i h : X → ℕ}

theorem top_small (a : C.Small d) (b : C.Small i) :
    C.Small (fun z => top (d z) (i z)) :=
  ((Small.const C 1).add ((Short.size_small a).mul (Taper.col_small a b))).add
    (((b.succ.mul a.succ).sub ((a.mod b.succ).mul (b.succ.sub (a.mod b.succ)))).div
      (Small.const C 2))

theorem stride_small (a : C.Small d) : C.Small (fun z => stride (d z)) := by
  apply (Large.shift (Short.size_small ((Small.const C 2).mul a))).small
    (((Small.const C 4).mul a).succ)
  intro z
  by_cases u : 1 ≤ d z
  · exact (step_le u).trans (Nat.le_succ _)
  · simp [show d z = 0 by omega]

theorem page_small (a : C.Small d) : C.Small (fun z => page (d z)) :=
  ((a.poly base_poly).div (stride_small a)).succ

theorem sample_small (a : C.Small d) (b : C.Small i) (u : C.Small h) :
    C.Small (fun z => sample (d z) (i z) (h z)) :=
  (Taper.col_small a b).add (((page_small a).add u).mul (stride_small a))

theorem active_check (a : C.Small d) (b : C.Small i) (u : C.Small h) :
    C.Checks (fun z => active (d z) (i z) (h z)) :=
  (((((Small.const C 2).mul b.succ).sub a).pairs.add b.succ).le u).and (u.lt (top_small a b))

theorem index_small_order (v : C.Small n) : C.Small (fun z => index (n z)) := by
  unfold index
  apply Taper.sum_small v.succ
  have a := index_small v.succ
  have t := v.weaken v.succ
  have e := ((a.poly base_poly).le t).and (t.lt (a.succ.poly base_poly))
  have r := (t.div (stride_small a)).sub (page_small a)
  exact Taper.pick e ((t.pairs.sub (t.mul a)).add (a.succ.pairs.add r)) (Small.const _ 0)

theorem selector_tape : TapePoly (fun n => Call.unary (index n)) :=
  (to_stack (index_small_order (root_poly .var))).tape

end GraphCounts.BitLayer.Triangle
