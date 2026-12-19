import GraphCounts.MarkParameters

/-! A marked refinement consumes a uniformly computable row. Its entries
may themselves be obtained by marked refinements at smaller depth. -/
namespace GraphCounts.While.Params
open Mark Decode
variable {X : Type} {C : Params X} {p : X → Plan}
variable {h b : X → ℕ} {v : ∀ z, Fin ((p z).B+1) → ℕ}

theorem Ready.samples (r : C.Ready p) (w : C.Small h)
    (a : (extend r.degree.succ).Large (fun z => v z.1 z.2)) :
    (extend r.degree.succ).Large
      (fun z => Plan.sample (p z.1) (v z.1) (h z.1) z.2.val) := by
  have t := r.pull (projection r.degree.succ)
  have i := index_small r.degree.succ
  have c := t.queryC i
  have n := t.queryN i
  have u := Large.shift c
  have num := (t.scale c).mul a
  have den := n.fact.mul (Large.shift (t.mark.energy c))
  have e := ((num.div den).div (u.pow (t.height.sub (w.weaken r.degree.succ)))).mod u
  simp only [Plan.sample,dif_pos (Fin.isLt _)]
  exact e

theorem Ready.recover (r : C.Ready p) (u : C.Small b) (w : C.Small h)
    (le : ∀ z, b z ≤ (p z).B)
    (a : (extend r.degree.succ).Large (fun z => v z.1 z.2)) :
    C.Large (fun z => Plan.recoverT (p z) (v z) (b z) (h z)) :=
  (interpolate_large r.origin r.degree (fun z => Plan.sample (p z) (v z) (h z))
    (r.samples (v := v) w a) (fun z => ⟨b z,Nat.lt_succ_of_le (le z)⟩) u).div
    (r.factor u w)

theorem Ready.refine (r : C.Ready p) (u : C.Small b) (w : C.Small h)
    (le : ∀ z, b z ≤ (p z).B)
    (a : (extend r.degree.succ).Large (fun z => v z.1 z.2)) :
    C.Large (fun z => refineStep (p z) (v z) (b z) (h z)) :=
  ((r.vertices.fact.mul (Large.shift (r.mark.energy r.cycles))).mul
    (r.recover (v := v) u w le a)).div (r.den u w)

end GraphCounts.While.Params
