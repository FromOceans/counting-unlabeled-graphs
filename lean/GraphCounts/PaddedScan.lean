import GraphCounts.EnumerationReduction

/-! A scan of a filtered type can instead use a rectangular enumeration
with zero outside the filter. No rank among successful indices is needed. -/
namespace GraphCounts.While.Params
open Finset

theorem padded_sum {Y : Type} [Fintype Y] (p : Y → Prop) [DecidablePred p]
    (f : Subtype p → ℕ) :
    ∑ y : Subtype p, f y = ∑ y : Y, if h : p y then f ⟨y,h⟩ else 0 := by
  let g := fun y => if h : p y then f ⟨y,h⟩ else 0
  have e := Fintype.sum_subtype_add_sum_subtype p g
  have yes (x : Subtype p) : g x.val = f x := dif_pos x.property
  have no (x : {x // ¬ p x}) : g x.val = 0 := dif_neg x.property
  simpa only [yes,no,sum_const_zero,add_zero] using e

variable {X : Type} {C : Params X} {d : X → ℕ}

theorem filtered_scan (a : C.Small d)
    (p : ∀ z, Fin (d z) → Prop) [∀ z, DecidablePred (p z)]
    (f : ∀ z, Fin (d z) → ℕ)
    (test : (extend a).Checks (fun y => p y.1 y.2))
    (body : (extend a).Large (fun y => f y.1 y.2)) :
    C.Large (fun z => ∑ i : Subtype (p z), f z i.val) := by
  have e (z : X) := padded_sum (p z) (fun i => f z i.val)
  simp only [e]
  exact sum_fin a (fun z i => if p z i then f z i else 0)
    (test.choose body (Large.const _ 0))

end GraphCounts.While.Params
