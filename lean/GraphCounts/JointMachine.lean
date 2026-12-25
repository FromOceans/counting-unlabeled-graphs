import GraphCounts.OracleLayer
import GraphCounts.RefineMachine
import GraphCounts.FamilyGCD

/-! Direct compilation of a fixed number of nested refinements. Mark
lengths, multiplicities and gcd sums all vary with the input. -/
namespace GraphCounts.While.Params
open Mark Mark.Joint Binary

def row {X : Type} (L : List (X → ℕ)) (z : X) := L.map (fun e => e z)

structure Cells {X : Type} (C : Params X) (L : List (X → ℕ))
    (m f : X → ℕ → ℕ) : Prop where
  pos : ∀ e ∈ L, ∀ z, 0 < e z
  len : ∀ e ∈ L, C.Small e
  mult : ∀ e ∈ L, C.Small (fun z => m z (e z))
  total : ∀ e ∈ L, C.Small (fun z => f z (e z))

theorem solve_with (k : ℕ) {X : Type} {C : Params X} {o : X → ℕ → ℕ} (g : C.Reads o)
    {n c : X → ℕ} {L : List (X → ℕ)} {m f : X → ℕ → ℕ}
    (length : L.length = k) (a₀ : C.Small n) (v : C.Small c)
    (hc : ∀ z, c z ≤ n z) (u : C.Cells L m f) :
    C.Large (fun z => solve (o z) (row L z) (n z) (c z) (m z) (f z)) := by
  induction k generalizing X with
  | zero =>
    have hl := List.eq_nil_of_length_eq_zero length
    simp only [hl,row,List.map_nil,solve]
    exact oracle_weight_large g a₀ (a₀.sub v)
  | succ k ih =>
    cases L with
    | nil => simp at length
    | cons d L =>
      have hd := u.len d (by simp)
      let p := fun z => Plan.make (n z) (c z) (d z)
      have r : C.Ready p := ready_make a₀ v hd
      have good (z : X) : (p z).Good := Plan.good_make (u.pos d (by simp) z) (hc z)
      have s := r.degree.succ
      let Y := Index (fun z => (p z).B+1)
      let t : Y → X := Sigma.fst
      let Q := fun y : Y => (p (t y)).C y.2.val
      let N := fun y : Y => (p (t y)).N y.2.val
      let F := fun y : Y => shift (d (t y)) (c (t y)) (Q y) (f (t y))
      let R := L.map (fun e => e ∘ t)
      have w := r.pull (projection s)
      have q : (extend s).Small Q := w.queryC (index_small s)
      have b : (extend s).Small N := w.queryN (index_small s)
      have cells : (extend s).Cells R (m ∘ t) F := by
        constructor
        · intro e he y
          obtain ⟨l,hl,rfl⟩ := List.mem_map.mp he
          exact u.pos l (by simp [hl]) (t y)
        · intro e he
          obtain ⟨l,hl,rfl⟩ := List.mem_map.mp he
          exact (u.len l (by simp [hl])).weaken s
        · intro e he
          obtain ⟨l,hl,rfl⟩ := List.mem_map.mp he
          exact (u.mult l (by simp [hl])).weaken s
        · intro e he
          obtain ⟨l,hl,rfl⟩ := List.mem_map.mp he
          have j := (u.len l (by simp [hl])).gcd hd
          exact ((u.total l (by simp [hl])).weaken s).add
            ((q.sub (v.weaken s)).mul (j.weaken s))
      have child := ih (L := R) (g.pull (projection s)) (by simpa [R] using length) b q
        (fun y => (good (t y)).feasible y.2.val) cells
      let vals := fun z (i : Fin ((p z).B+1)) =>
        solve (o z) (row L z) ((p z).N i) ((p z).C i) (m z) (shift (d z) (c z) ((p z).C i) (f z))
      have computed : (extend s).Large (fun y => vals y.1 y.2) := by
        simpa only [R,row,List.map_map,Function.comp_def,t,N,Q,F,vals] using child
      simp only [row,List.map_cons,solve]
      exact r.refine (v := vals) (v.sub (u.mult d (by simp)))
        ((hd.mul v).sub (u.total d (by simp)))
        (fun z => (Nat.sub_le _ _).trans (good z).cB) computed

theorem solve_large (g : GraphTapePoly) (k : ℕ) {X : Type} {C : Params X}
    {n c : X → ℕ} {L : List (X → ℕ)} {m f : X → ℕ → ℕ}
    (length : L.length = k) (a₀ : C.Small n) (v : C.Small c)
    (hc : ∀ z, c z ≤ n z) (u : C.Cells L m f) :
    C.Large (fun z => solve a (row L z) (n z) (c z) (m z) (f z)) :=
  solve_with k (graph_reads C g) length a₀ v hc u

end GraphCounts.While.Params
