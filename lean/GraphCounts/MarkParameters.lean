import GraphCounts.LayerMachine

/-! Unary access to the sampling plan and binary access to its scaling
factors. The plan can be rebuilt under each new loop index. -/
namespace GraphCounts.While.Params
open Mark Decode
variable {X Y : Type} {C : Params X} {E : Params Y}
variable {n c d b h j : X → ℕ} {p : X → Plan}

structure Ready (C : Params X) (p : X → Plan) : Prop where
  vertices : C.Small (fun z => (p z).n)
  cycles : C.Small (fun z => (p z).c)
  mark : C.Small (fun z => (p z).d)
  height : C.Small (fun z => (p z).H)
  degree : C.Small (fun z => (p z).B)
  size : C.Small (fun z => (p z).S)
  origin : C.Small (fun z => (p z).x)

theorem Ready.pull (r : C.Ready p) {u : Y → X} (a : Preserves C E u) :
    E.Ready (fun y => p (u y)) :=
  ⟨a.small r.vertices,a.small r.cycles,a.small r.mark,a.small r.height,
    a.small r.degree,a.small r.size,a.small r.origin⟩

theorem ready_make (a : C.Small n) (v : C.Small c) (w : C.Small d) :
    C.Ready (fun z => Plan.make (n z) (c z) (d z)) := by
  have H := w.mul v
  have δ := a.add H
  have B := (Small.const C 32).mul (H.add δ).succ
  have S := (w.mul B).add δ
  have t := (Small.const C 32).mul ((((S.add B).add w).add δ).add v).succ
  refine ⟨a,v,w,H,B,S,?_⟩
  simp only [Plan.make,pow_two]
  exact (Small.const C 64).mul (t.succ.mul t.succ)

theorem Ready.queryC (r : C.Ready p) (i : C.Small j) :
    C.Small (fun z => (p z).C (j z)) := r.origin.add i

theorem Ready.queryN (r : C.Ready p) (i : C.Small j) :
    C.Small (fun z => (p z).N (j z)) :=
  r.vertices.add (r.mark.mul ((r.queryC i).sub r.cycles))

theorem Small.energy (a : C.Small d) (v : C.Small b) :
    C.Small (fun z => U (d z) (b z)) :=
  (v.mul (a.div (Small.const C 2))).add (a.mul v.pairs)

theorem Ready.scale (r : C.Ready p) (v : C.Small c) :
    C.Large (fun z => Mark.scale (c z) (p z).d (p z).S (p z).B (p z).H) :=
  (((r.size.fact.mul (Large.shift (r.mark.energy r.degree))).mul
    (r.mark.large.pow v)).mul v.fact).mul (Large.shift (r.height.mul v))

theorem Ready.factor (r : C.Ready p) (v : C.Small b) (w : C.Small h) :
    C.Large (fun z => multiplier (p z).d (p z).S (p z).B
      (sizeAt (p z).n (p z).c (p z).d) (h z) (b z)) :=
  ((v.fact.mul (r.size.fact.div
    (r.vertices.sub (r.mark.mul (r.cycles.sub v))).fact)).mul (r.mark.large.pow v)).mul
    (Large.shift (((r.mark.energy r.degree).sub (r.mark.energy v)).add (w.mul v)))

theorem Ready.den (r : C.Ready p) (v : C.Small b) (w : C.Small h) :
    C.Large (fun z => Mark.den (p z).n (p z).c (p z).d (b z) (h z)) := by
  have t := r.cycles.sub v
  exact ((r.vertices.sub (r.mark.mul t)).fact.mul ((r.mark.large.pow t).mul t.fact)).mul
    (Large.shift ((r.mark.energy v).add (w.mul t)))

end GraphCounts.While.Params
