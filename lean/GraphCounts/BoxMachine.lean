import GraphCounts.TriangleBox
import GraphCounts.UniformFamilies

/-! A uniform sum over all targets. Only the predicate on the data and
the common correction factor are needed from the verifier. -/
namespace GraphCounts.While.Params
open Decode Decode.Row Finset
variable {X : Type} {C : Params X} {k : ℕ} {r Z : X → ℕ}

set_option maxHeartbeats 1000000 in
theorem sum_box (a : C.Small r) (F : ∀ z, Box k (r z) → ℕ)
    (h : ∀ ⦃Y : Type⦄ ⦃D : Params Y⦄ ⦃t : Y → X⦄, Preserves C D t →
      ∀ b : ∀ y, Box k (r (t y)), (∀ j, D.Small (fun y => sizes (b y) j)) →
        D.TargetData (fun y => target (b y)) → D.Large (fun y => F (t y) (b y))) :
    C.Large (fun z => ∑ b, F z b) := by
  simp only [box_sum]
  refine sum_fixed (I := Fin k) a.succ (fun z s =>
    ∑ c, ∑ f, ∑ w, F z (packBox s c f w)) ?_
  intro Y D t p s hs
  refine sum_fixed (I := Fin k) (p.small a.succ) (fun y c =>
    ∑ f, ∑ w, F (t y) (packBox (s y) c f w)) ?_
  intro Y' D' t' q c hc
  refine sum_fixed (I := Fin k) (q.small (p.small a.succ)) (fun y f =>
    ∑ w, F (t (t' y)) (packBox (s (t' y)) (c y) f w)) ?_
  intro Y'' D'' t'' l f hf
  refine sum_fixed (I := Cell k) (l.small (q.small (p.small (a.mul a).succ)))
    (fun y w => F (t (t' (t'' y))) (packBox (s (t' (t'' y))) (c (t'' y)) (f y) w)) ?_
  intro A B u v w hw
  refine h (t := fun y => t (t' (t'' (u y)))) (fun e => v (l (q (p e))))
    (fun y => packBox (s (t' (t'' (u y)))) (c (t'' (u y))) (f (u y)) (w y))
    (fun j => v.small (l.small (q.small (hs j)))) ?_
  exact ⟨fun j => v.small (l.small (hc j)),fun j => v.small (hf j),fun i j => hw (upper i j)⟩

def FilterData (C : Params X) (P : X → (Fin k → ℕ) → Target k → Bool) :=
  ∀ ⦃Y : Type⦄ ⦃D : Params Y⦄ ⦃t : Y → X⦄, Preserves C D t →
    ∀ {n : Y → Fin k → ℕ} {u : Y → Target k},
    (∀ j, D.Small (fun y => n y j)) → D.TargetData u →
    D.Checks (fun y => P (t y) (n y) (u y) = true)

theorem accepted_with {o : X → ℕ → ℕ} (g : C.Reads o)
    (ag : ∀ x, ∀ j ≤ tupleBound k (k*r x), o x j = GraphCounts.a j) (a : C.Small r) (z : C.Large Z)
    (P : X → (Fin k → ℕ) → Target k → Bool) (chk : C.FilterData P) :
    C.Large (fun x => ∑ b : Accepted (P x) (r x),
      directFamilies GraphCounts.a (sizes b.val) (target b.val) (Z x)) := by
  have e (x : X) := padded_sum (fun b : Box k (r x) => P x (sizes b) (target b) = true)
    (fun b => directFamilies GraphCounts.a (sizes b.val) (target b.val) (Z x))
  simp only [Accepted,e]
  refine sum_box a (fun x b => if P x (sizes b) (target b) then
    directFamilies GraphCounts.a (sizes b) (target b) (Z x) else 0) ?_
  intro Y D t p b hn hu
  exact (chk p (n := fun y => sizes (b y)) hn hu).choose
    (families_with (n := fun y => sizes (b y)) (g.pull p) (by
      intro y j hj
      exact ag (t y) j ((tupleQuery_le _ hj).trans
        (Row.poly_mono (tupleBound_poly k) (Layout.box_size (b y)))))
      hn hu (p.large z)) (Large.const D 0)

theorem accepted_large (g : GraphTapePoly) (a : C.Small r) (z : C.Large Z)
    (P : X → (Fin k → ℕ) → Target k → Bool) (chk : C.FilterData P) :
    C.Large (fun x => ∑ b : Accepted (P x) (r x),
      directFamilies GraphCounts.a (sizes b.val) (target b.val) (Z x)) :=
  accepted_with (graph_reads C g) (fun _ _ _ => rfl) a z P chk

end GraphCounts.While.Params
