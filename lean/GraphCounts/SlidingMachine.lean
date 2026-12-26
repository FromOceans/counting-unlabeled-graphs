import GraphCounts.BitHistory

/-! Run the sliding decoder inside any parameter context with access
to the prescribed bits. The history starts empty. -/
namespace GraphCounts.BitLayer
open While While.Params Mark.Joint Binary

theorem height_poly : NatPolynomial height :=
  ((NatPolynomial.const 4).mul NatPolynomial.var.square).add (.const 1)

theorem base_poly : NatPolynomial base := by
  have a := (NatPolynomial.const 64).mul (NatPolynomial.var.add (.const 1)).square
  have b := (NatPolynomial.const 2).mul NatPolynomial.var.square.square
  simpa only [base,← pow_mul] using a.add b

theorem span_poly : NatPolynomial span :=
  ((NatPolynomial.const 2).mul .var).add (.const 1)

theorem steps_poly : NatPolynomial steps := height_poly.mul span_poly

variable {X : Type} {C : Params X} {d t m : X → ℕ} {o : X → ℕ → ℕ}

theorem predict_large (a : C.Small d) (b : C.Large m) (g : C.Reads o) :
    C.Large (fun x => predict (m x) (2*d x) (o x)) := by
  have n := a.poly span_poly
  have i := index_small n
  have c := (b.sub (Large.const C 1)).weaken n
  have s := While.Params.sum n (fun x j =>
    (m x-1)^(j+1) * fastChoose (span (d x)) (j+1) * o x j)
    (((c.pow i.succ).mul ((n.weaken n).choose i.succ)).mul (g (projection n) i))
  exact (((Large.const C 0).add b).sub (s.mod b)).mod b

theorem history_fits (a : C.Small d) :
    FitsLoop (a.poly steps_poly) (fun x => history (d x)) := by
  have n := a.poly steps_poly
  have b := (n.weaken n).mul ((Small.const _ 1).add
    ((Small.const _ 2).mul ((a.poly height_poly).weaken n)))
  obtain ⟨r,h,e⟩ := b.bound
  refine ⟨r,h,fun z => ?_⟩
  have u : clockIndex z ≤ steps (d z.1) := Nat.sub_le _ _
  exact (history_bound _ u).trans ((Nat.mul_le_mul_right _ u).trans (e z))

theorem history_step (a : C.Small d) (b : C.Small t)
    (input : C.Easy (fun x => history (d x) (t x)))
    (g : C.Large (fun x => probe (base (d x)+t x)))
    (p : ∀ x, 1 ≤ d x) (u : ∀ x, t x < steps (d x)) :
    C.Easy (fun x => history (d x) (t x+1)) := by
  have m := Large.shift (b.div (a.poly span_poly))
  have v := (predict_large a m (read_history input)).add (m.mul g)
  have r : C.Large (fun x => residue (d x) (t x)) := by
    convert v using 1
    funext x
    exact (update_value (p x) (u x)).symm
  simp only [push_history]
  exact (Easy.payload r).append input

theorem history_easy (a : C.Small d) (p : ∀ x, 1 ≤ d x) (g : C.Reads o)
    (ok : ∀ x N, required (d x) N → o x N = probe N) :
    C.Easy (fun x => history (d x) (steps (d x))) := by
  have n := a.poly steps_poly
  have f := history_fits a
  apply iterate_word n f (fun _ => empty_history _)
  have v : Preserves (extend n) (stateCtx n f) id := state_preserves n f
  have w : Preserves C (stateCtx n f) Sigma.fst := Preserves.trans (projection n) v
  have k := v.small (clock_small n)
  have e (z : Params.Index (fun x => steps (d x))) : clockIndex z < steps (d z.1) := by
    have : z.2.val < steps (d z.1) := z.2.isLt
    dsimp only [clockIndex]
    omega
  refine history_step (w.small a) k (argument (stateCtx n f) none) ?_ (fun z => p z.1) e
  convert g w (((w.small a).poly base_poly).add k) using 1
  funext z
  exact (ok z.1 _ (used (p z.1) (e z))).symm

end GraphCounts.BitLayer
