import GraphCounts.UniformPlan

/-! Evaluate every part of the tuple target predicate on the histogram
coordinates alone. Mixed-radix extraction follows a fixed order of cells. -/
namespace GraphCounts.While.Params
open Decode Finset
variable {X : Type} {C : Params X} {k : ℕ}
variable {p : X → ℕ → ℕ} {u : X → Target k} {c v : X → ℕ}

structure TargetData (C : Params X) (u : X → Target k) : Prop where
  cycles : ∀ i, C.Small (fun z => (u z).cycles i)
  fixed : ∀ i, C.Small (fun z => (u z).fixed i)
  matrix : ∀ i j, C.Small (fun z => (u z).matrix i j)

theorem TargetData.digit (b : C.TargetData u) (i : Cell k) :
    C.Small (fun z => (u z).digit i) :=
  (Small.const C (if i.val.1 = i.val.2 then 1 else 2)).mul (b.matrix _ _)

theorem matrix_check (a : ∀ i, C.Small (fun z => p z i)) (b : C.TargetData u)
    (L : List (Cell k)) (h : C.Small v) :
    C.Checks (fun z => readWeights (L.map (cellWeight (p z))) (v z) =
      L.map (u z).digit) := by
  induction L generalizing v with
  | nil => simpa [readWeights] using Checks.const C True
  | cons i L ih =>
    have w : C.Small (fun z => cellWeight (p z) i) := small_prod (retained i) p a
    simpa only [List.map_cons,readWeights,List.cons.injEq] using
      ((h.div w).eq (b.digit i)).and (ih (h.mod w))

theorem miss_small {q f : X → ℕ} (a : C.Small q) (h : C.Small c) (b : C.Small f) :
    C.Small (fun z => readMiss (q z) (c z) (f z)) :=
  ((a.mul h).sub b).div (a.sub (Small.const C 1))

theorem target_check {m f : X → ℕ → ℕ}
    (a : ∀ i, C.Small (fun z => p z i)) (b : C.TargetData u)
    (h : C.Small c) (e : C.Small v) (t : C.Small (fun z => f z 2))
    (s : ∀ i, C.Small (fun z => f z (p z i)))
    (r : ∀ i : Fin k, C.Small (fun z => m z (groupScale (p z) i))) :
    C.Checks (fun z => (u z).accepts (p z) (indices k) (c z) (v z) (m z) (f z)) := by
  have miss := fun i => miss_small (a i) h (s i)
  have score := small_sum (range k) (fun z i => readMiss (p z i) (c z) (f z (p z i))) miss
  have ca := Checks.finite
    (fun z (i : Fin k) => readMiss (p z i) (c z) (f z (p z i)) = (u z).cycles i)
    (fun i => (miss i.val).eq (b.cycles i))
  have cb := Checks.finite
    (fun z (i : Fin k) => m z (groupScale (p z) i) = (u z).fixed i)
    (fun i => (r i).eq (b.fixed i))
  have two := Small.const C 2
  have cc := matrix_check (p := p) a b (orderCells (triangle (indices k)))
    ((two.mul e).add ((two.mul h).sub t))
  exact (score.eq h).and (ca.and (cb.and cc))

end GraphCounts.While.Params
