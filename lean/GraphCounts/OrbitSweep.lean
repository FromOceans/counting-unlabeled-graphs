import GraphCounts.MergedColumns

/-! Sum over the orbit coordinate while holding a single table of
multiplicities and gcd sums fixed. The two lookups work under any
extension of the unary parameters. -/
namespace GraphCounts.While.Params
open Decode Mark.Joint Finset
variable {k : ℕ} {X Y : Type} {C : Params X} {E : Params Y}
variable {n : X → Fin k → ℕ} {u : X → Target k} {m f : X → ℕ → ℕ}

def Table (C : Params X) (m : X → ℕ → ℕ) :=
  ∀ ⦃Y : Type⦄ ⦃E : Params Y⦄ ⦃t : Y → X⦄, Preserves C E t →
    E.Lookup (fun y => m (t y))

theorem TargetData.pull (b : C.TargetData u) {t : Y → X} (w : Preserves C E t) :
    E.TargetData (fun y => u (t y)) :=
  ⟨fun i => w.small (b.cycles i),fun i => w.small (b.fixed i),
   fun i j => w.small (b.matrix i j)⟩

noncomputable def sweep (n : Fin k → ℕ) (u : Target k) (m f : ℕ → ℕ) :=
  ∑ i ∈ range ((planSize n).choose 2 + 1), column n u i m f

set_option maxHeartbeats 1000000 in
theorem sweep_with {o : X → ℕ → ℕ} (g : C.Reads o)
    (ag : ∀ z, ∀ j ∈ tupleQueries (n z), o z j = GraphCounts.a j) (a : ∀ j, C.Small (fun z => n z j))
    (b : C.TargetData u) (r : C.Table m) (s : C.Table f) :
    C.Large (fun z => sweep (n z) (u z) (m z) (f z)) := by
  have d := (merged_small (n := n) a).pairs.succ
  have w : Preserves C (extend d) Sigma.fst := projection d
  refine sum d (fun z i => column (n z) (u z) i (m z) (f z)) ?_
  exact column_with (C := extend d) (n := fun y => n y.1) (u := fun y => u y.1)
    (i := fun y => y.2.val) (m := fun y => m y.1) (f := fun y => f y.1)
    (g.pull w) (fun y => ag y.1) (fun j => (a j).weaken d) (b.pull w) (index_small d) (r w) (s w)

theorem sweep_large (g : GraphTapePoly) (a : ∀ j, C.Small (fun z => n z j))
    (b : C.TargetData u) (r : C.Table m) (s : C.Table f) :
    C.Large (fun z => sweep (n z) (u z) (m z) (f z)) :=
  sweep_with (n := n) (graph_reads C g) (fun _ _ _ => rfl) a b r s

abbrev Coordinates (n : Fin k → ℕ) :=
  (d : ↥(marks n).toFinset) → Fin (planSize n+1) × Fin (d.val*planSize n+1)

def getM {n : Fin k → ℕ} (x : Coordinates n) :=
  multiplicities (L := marks n) (n := planSize n) (0,x)

def getF {n : Fin k → ℕ} (x : Coordinates n) :=
  sums (L := marks n) (n := planSize n) (0,x)

theorem merged_sweeps (n : Fin k → ℕ) (u : Target k) :
    directMerged a n u = ∑ x : Coordinates n, sweep n u (getM (n := n) x) (getF (n := n) x) := by
  rw [merged_columns,Fintype.sum_prod_type,sum_comm]
  apply sum_congr rfl
  intro x _
  rw [sweep,← Fin.sum_univ_eq_sum_range]
  rfl

end GraphCounts.While.Params
