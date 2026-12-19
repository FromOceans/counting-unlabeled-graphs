import GraphCounts.OrbitSweep

/-! Isolate the remaining histogram enumeration task. A scan supplies
one index for each coordinate table, with uniform lookups under loops.
No arithmetic program generator is required by this route. -/
namespace GraphCounts.While.Params
open Decode Finset
variable {k : ℕ} {X : Type} {C : Params X}
variable {n : X → Fin k → ℕ} {u : X → Target k} {Z d : X → ℕ}

theorem sum_fin (a : C.Small d) (f : ∀ z, Fin (d z) → ℕ)
    (h : (extend a).Large (fun y => f y.1 y.2)) :
    C.Large (fun z => ∑ j, f z j) := by
  let g := fun z j => if hj : j < d z then f z ⟨j,hj⟩ else 0
  have e (z : X) : (∑ j, f z j) = ∑ j ∈ range (d z), g z j := by
    rw [← Fin.sum_univ_eq_sum_range]
    simp only [g,dif_pos (Fin.isLt _)]
  simp only [e]
  apply sum a g
  simpa only [g,dif_pos (Fin.isLt _)] using h

structure Scan (C : Params X) (n : X → Fin k → ℕ) where
  count : X → ℕ
  size : C.Small count
  index : ∀ z, Fin (count z) ≃ Coordinates (n z)
  mult : (extend size).Table (fun y => getM (n := n y.1) (index y.1 y.2))
  total : (extend size).Table (fun y => getF (n := n y.1) (index y.1 y.2))

theorem Scan.merged (r : C.Scan n) (g : GraphTapePoly)
    (a : ∀ j, C.Small (fun z => n z j)) (b : C.TargetData u) :
    C.Large (fun z => directMerged GraphCounts.a (n z) (u z)) := by
  let F := fun z (x : Coordinates (n z)) =>
    sweep (n z) (u z) (getM (n := n z) x) (getF (n := n z) x)
  have eq (z : X) : directMerged GraphCounts.a (n z) (u z) =
      ∑ j, F z (r.index z j) :=
    (merged_sweeps _ _).trans ((r.index z).sum_comp (F z)).symm
  simp only [eq]
  refine sum_fin r.size (fun z j => F z (r.index z j)) ?_
  exact sweep_large (C := extend r.size) (n := fun y => n y.1) (u := fun y => u y.1)
    g (fun j => (a j).weaken r.size) (b.pull (projection r.size)) r.mult r.total

theorem vertex_large (a : ∀ j, C.Small (fun z => n z j)) :
    C.Large (fun z => vertexFactor (n z)) := by
  have e (s : Finset (Fin k)) : C.Large (fun z => ∏ i ∈ s, (n z i).factorial) := by
    induction s using Finset.induction_on with
    | empty => simpa using Large.const C 1
    | @insert i s hi ih => simpa only [prod_insert hi] using (a i).fact.mul ih
  exact e univ

theorem Scan.families (r : C.Scan n) (g : GraphTapePoly)
    (a : ∀ j, C.Small (fun z => n z j)) (b : C.TargetData u) (w : C.Large Z) :
    C.Large (fun z => directFamilies GraphCounts.a (n z) (u z) (Z z)) := by
  have norm := normalize_large (n := n) (p := fun z => tagsFor (n z))
    (c := fun z => (u z).cycles) a b.cycles (tags_small (n := n) a) (indices k)
  have tuples := ((r.merged g a b).mul norm).div (merged_small (n := n) a).fact
  exact (tuples.mul w).div (vertex_large (n := n) a)

end GraphCounts.While.Params
