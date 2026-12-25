import GraphCounts.CubeMachine

/-! Direct tuple-family evaluation without an enumeration hypothesis
for histogram coordinates. -/
namespace GraphCounts.While.Params
open Decode Mark.Joint Finset
variable {X : Type} {C : Params X} {k : ℕ} {n : X → Fin k → ℕ}
variable {u : X → Target k} {Z : X → ℕ}

theorem merged_tally (n : Fin k → ℕ) (u : Target k) :
    directMerged a n u = Cube.tally (planSize n) (marks n).toFinset (sweep n u) := by
  rw [merged_sweeps,Cube.tally]
  apply sum_congr rfl
  intro x _
  have m : getM (n := n) x = Cube.mult x := by
    funext d
    by_cases h : d ∈ (marks n).toFinset <;> simp [getM,multiplicities,Cube.mult,Cube.read,h]
  have f : getF (n := n) x = Cube.total x := by
    funext d
    by_cases h : d ∈ (marks n).toFinset <;> simp [getF,sums,Cube.total,Cube.read,h]
  rw [m,f]

theorem merged_with {o : X → ℕ → ℕ} (g : C.Reads o)
    (ag : ∀ z, ∀ j ∈ tupleQueries (n z), o z j = GraphCounts.a j) (a : ∀ j, C.Small (fun z => n z j))
    (b : C.TargetData u) :
    C.Large (fun z => directMerged GraphCounts.a (n z) (u z)) := by
  have eq (z : X) : (marks (n z)).toFinset = (row (candidates n) z).toFinset := by
    rw [marks,← candidates_eq]
    ext
    simp
  simp only [merged_tally,eq]
  refine Cube.enumerate (candidates n) (candidates_small (n := n) a)
    (Preserves.refl C) (merged_small (n := n) a) (fun z => sweep (n z) (u z)) ?_
  intro Y E t w m f r s
  exact sweep_with (n := fun y => n (t y)) (g.pull w) (fun y => ag (t y)) (fun j => w.small (a j)) (b.pull w) r s

theorem merged_large (g : GraphTapePoly) (a : ∀ j, C.Small (fun z => n z j))
    (b : C.TargetData u) :
    C.Large (fun z => directMerged GraphCounts.a (n z) (u z)) :=
  merged_with (n := n) (graph_reads C g) (fun _ _ _ => rfl) a b

theorem families_with {o : X → ℕ → ℕ} (g : C.Reads o)
    (ag : ∀ z, ∀ j ∈ tupleQueries (n z), o z j = GraphCounts.a j) (a : ∀ j, C.Small (fun z => n z j))
    (b : C.TargetData u) (w : C.Large Z) :
    C.Large (fun z => directFamilies GraphCounts.a (n z) (u z) (Z z)) := by
  have norm := normalize_large (n := n) (p := fun z => tagsFor (n z))
    (c := fun z => (u z).cycles) a b.cycles (tags_small (n := n) a) (indices k)
  have tuples := ((merged_with (n := n) g ag a b).mul norm).div (merged_small (n := n) a).fact
  exact (tuples.mul w).div (vertex_large (n := n) a)

theorem families_large (g : GraphTapePoly) (a : ∀ j, C.Small (fun z => n z j))
    (b : C.TargetData u) (w : C.Large Z) :
    C.Large (fun z => directFamilies GraphCounts.a (n z) (u z) (Z z)) :=
  families_with (n := n) (graph_reads C g) (fun _ _ _ => rfl) a b w

end GraphCounts.While.Params
