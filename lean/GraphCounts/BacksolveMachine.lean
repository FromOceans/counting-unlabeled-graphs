import GraphCounts.BacksolveStore

/-! Uniform modular interpolation by a descending coefficient loop. -/
namespace GraphCounts.BitLayer.Backsolve
open While While.Params Binary Mark.Joint
variable {X : Type} {C : Params X} {D x m t h : X → ℕ} {f c prev : X → ℕ → ℕ}

theorem choose_large (a : C.Small x) (b : C.Small D) :
    C.Large (fun z => (x z).choose (D z)) := by
  simpa only [fastChoose_eq] using a.choose b

theorem difference_large (a : C.Large m) (b : C.Small D) (u : C.Reads f) :
    C.Large (fun z => diffSum (m z-1) (D z) (f z) 0) := by
  have s := b.succ
  have i := index_small s
  have r := (a.sub (Large.const C 1)).weaken s
  have d := b.weaken s
  simp only [diffSum,zero_add]
  exact While.Params.sum s (fun z j => (m z-1)^j * (D z).choose j * f z (D z-j))
    (((r.pow i).mul (choose_large d i)).mul (u (projection s) (d.sub i)))

theorem back_large (a : C.Large m) (b : C.Small D) (v : C.Small x) (s : C.Small t)
    (u : C.Reads f) (p : C.Reads prev) :
    C.Large (fun z => back (m z) (x z) (D z) (t z) (f z) (prev z)) := by
  have l := difference_large a (b.sub s) u
  have i := index_small s
  have r := While.Params.sum s (fun z j => (x z).choose (j+1) * prev z j)
    ((choose_large (v.weaken s) i.succ).mul (p (projection s) i))
  exact ((l.add a).sub (r.mod a)).mod a

theorem next_table (a : C.Small D) (b : C.Small h) (v : C.Small x) (s : C.Small t)
    (u : C.Reads f) (ht : ∀ z, t z ≤ D z)
    (ok : ∀ z j, j ≤ D z → f z j ≡ binEval (c z) (D z) (x z+j) [MOD 2^h z])
    (w : C.Easy (fun z => table (c z) (D z) (h z) (t z))) :
    C.Easy (fun z => table (c z) (D z) (h z) (t z+1)) := by
  have p := read_dynamic (f := fun z => entries (c z) (D z) (h z) (t z)) (k := t) w
  have r : C.Large (fun z => c z (D z-t z) % 2^h z) := by
    convert back_large (Large.shift b) a v s u p using 1
    funext z
    exact (back_ok (Nat.two_pow_pos _) (ht z) (ok z) (fun j hj => if_pos hj)).symm
  simp only [prepend _ _ _ _ (ht _)]
  exact (Easy.payload r).append w

theorem interpolate (a : C.Small D) (b : C.Small h) (v : C.Small x) (u : C.Reads f)
    (ok : ∀ z j, j ≤ D z → f z j ≡ binEval (c z) (D z) (x z+j) [MOD 2^h z]) :
    C.Easy (fun z => table (c z) (D z) (h z) (D z+1)) := by
  have n := a.succ
  have fit := table_fits (c := c) a b
  apply iterate_word n fit (fun _ => empty _ _ _)
  have g : Preserves (extend n) (stateCtx n fit) id := state_preserves n fit
  have w : Preserves C (stateCtx n fit) Sigma.fst := Preserves.trans (projection n) g
  apply next_table (w.small a) (w.small b) (w.small v) (g.small (clock_small n))
    (u.pull w) _ (fun z => ok z.1) (argument (stateCtx n fit) none)
  intro z
  dsimp only [clockIndex,id_eq]
  omega

end GraphCounts.BitLayer.Backsolve
