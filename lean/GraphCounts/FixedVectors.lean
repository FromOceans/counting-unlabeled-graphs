import GraphCounts.PaddedScan

/-! Sums over vectors with a fixed finite index type, variable alphabet
size and uniformly computable summands. -/
namespace GraphCounts.While.Params
open Finset
variable {X : Type} {C : Params X} {r : X → ℕ}

theorem sum_vector (k : ℕ) (a : C.Small r) (F : ∀ z, (Fin k → Fin (r z)) → ℕ)
    (h : ∀ ⦃Y : Type⦄ ⦃D : Params Y⦄ ⦃t : Y → X⦄, Preserves C D t →
      ∀ v : ∀ y, Fin k → Fin (r (t y)), (∀ i, D.Small (fun y => (v y i).val)) →
        D.Large (fun y => F (t y) (v y))) :
    C.Large (fun z => ∑ v, F z v) := by
  induction k generalizing X with
  | zero =>
    simp only [Fintype.sum_unique]
    exact h (Preserves.refl C) (fun _ => default) (fun i => Fin.elim0 i)
  | succ k ih =>
    have e (z : X) : (∑ v, F z v) =
        ∑ i : Fin (r z), ∑ v : Fin k → Fin (r z), F z (Fin.cons i v) := by
      rw [← (Fin.consEquiv (fun _ : Fin (k+1) => Fin (r z))).sum_comp,Fintype.sum_prod_type]
      rfl
    simp only [e]
    refine sum_fin a (fun z i => ∑ v : Fin k → Fin (r z), F z (Fin.cons i v)) ?_
    refine ih (a.weaken a) (fun z v => F z.1 (Fin.cons z.2 v)) ?_
    intro Y D t w v b
    apply h (t := fun y => (t y).1) (fun l => w (l.weaken a))
      (fun y => Fin.cons (t y).2 (v y))
    intro i
    cases i using Fin.cases with
    | zero => simpa only [Fin.cons_zero] using w.small (index_small a)
    | succ i => simpa only [Fin.cons_succ] using b i

theorem sum_fixed {I : Type} [Fintype I] [DecidableEq I] (a : C.Small r) (F : ∀ z, (I → Fin (r z)) → ℕ)
    (h : ∀ ⦃Y : Type⦄ ⦃D : Params Y⦄ ⦃t : Y → X⦄, Preserves C D t →
      ∀ v : ∀ y, I → Fin (r (t y)), (∀ i, D.Small (fun y => (v y i).val)) →
        D.Large (fun y => F (t y) (v y))) :
    C.Large (fun z => ∑ v, F z v) := by
  classical
  let e := Fintype.equivFin I
  have eq (z : X) : (∑ v, F z v) = ∑ v : Fin (Fintype.card I) → Fin (r z),
      F z (fun i => v (e i)) :=
    ((Equiv.arrowCongr e.symm (Equiv.refl (Fin (r z)))).sum_comp (F z)).symm
  simp only [eq]
  refine sum_vector _ a (fun z v => F z (fun i => v (e i))) ?_
  intro Y D t w v b
  exact h w (fun y i => v y (e i)) (fun i => b (e i))

end GraphCounts.While.Params
