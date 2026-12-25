import GraphCounts.CoordinateCube

/-! Uniform nested sums over a varying set of coordinates. A duplicate
key skips both loops, so each table contributes exactly once. -/
namespace GraphCounts.While.Params
open Finset
variable {X Y : Type} {C : Params X} {E : Params Y}

theorem Checks.select {p : X → Prop} [∀ z, Decidable (p z)] {a b : X → ℕ}
    (h : C.Checks p) (u : C.Small a) (v : C.Small b) :
    C.Small (fun z => if p z then a z else b z) :=
  (h.choose u.large v.large).small (u.add v) (fun z => by split <;> omega)

theorem Table.zero (C : Params X) : C.Table (fun _ _ => 0) := by
  intro Y D t h i b
  exact Small.const _ 0

theorem Table.put {d v : X → ℕ} {m : X → ℕ → ℕ}
    (a : C.Small d) (b : C.Small v) (h : C.Table m) :
    C.Table (fun z => Cube.put (d z) (v z) (m z)) := by
  intro Y D t w i j
  exact (j.eq (w.small a)).select (w.small b) (h w j)

namespace Cube

abbrev Body := (ℕ → ℕ) → (ℕ → ℕ) → ℕ

def Computable (C : Params X) (F : X → Body) :=
  ∀ ⦃Y : Type⦄ ⦃D : Params Y⦄ ⦃t : Y → X⦄, Preserves C D t →
    ∀ {m f : Y → ℕ → ℕ}, D.Table m → D.Table f → D.Large (fun y => F (t y) (m y) (f y))

theorem step (N d : ℕ) (S : Finset ℕ) (F : Body) :
    tally N (insert d S) F = if d ∈ S then tally N S F else
      ∑ i : Fin (N+1), ∑ j : Fin (d*N+1),
        tally N S (fun m f => F (put d i.val m) (put d j.val f)) := by
  split
  · next h => rw [insert_eq_of_mem h]
  · next h => exact fresh N h F

set_option maxHeartbeats 800000 in
theorem enumerate (L : List (X → ℕ)) (a : ∀ e ∈ L, C.Small e)
    {t : Y → X} (p : Preserves C E t) {N : Y → ℕ} (b : E.Small N)
    (F : Y → Body) (h : Computable E F) :
    E.Large (fun y => tally (N y) (row L (t y)).toFinset (F y)) := by
  induction L generalizing Y with
  | nil =>
    simp only [row,List.map_nil,List.toFinset_nil,empty]
    exact h (Preserves.refl E) (Table.zero E) (Table.zero E)
  | cons d L ih =>
    have r := p.small (a d (by simp))
    have tail : ∀ e ∈ L, C.Small e := fun e he => a e (by simp [he])
    have test : E.Checks (fun y => d (t y) ∈ (row L (t y)).toFinset) := by
      simpa only [List.mem_toFinset,row,List.mem_map] using
        Checks.any L (fun y e => e (t y) = d (t y))
          (fun e he => (p.small (tail e he)).eq r)
    simp only [row,List.map_cons,List.toFinset_cons,step]
    refine test.choose (ih tail p b F h) ?_
    have i := b.succ
    have j := (r.mul b).succ.weaken i
    refine sum_fin i (fun y u => ∑ v : Fin (d (t y)*N y+1),
      tally (N y) (row L (t y)).toFinset
        (fun m f => F y (put (d (t y)) u.val m) (put (d (t y)) v.val f))) ?_
    refine sum_fin j (fun z v => tally (N z.1) (row L (t z.1)).toFinset
      (fun m f => F z.1 (put (d (t z.1)) z.2.val m) (put (d (t z.1)) v.val f))) ?_
    have w : Preserves E (extend j) (fun z => z.1.1) :=
      fun l => (l.weaken i).weaken j
    refine ih tail (p.trans w) (w.small b) (fun z m f =>
      F z.1.1 (put (d (t z.1.1)) z.1.2.val m) (put (d (t z.1.1)) z.2.val f)) ?_
    intro Z D s l m f hm hf
    exact h (w.trans l) (Table.put (l.small (w.small r))
      (l.small ((index_small i).weaken j)) hm)
      (Table.put (l.small (w.small r)) (l.small (index_small j)) hf)

end Cube
end GraphCounts.While.Params
