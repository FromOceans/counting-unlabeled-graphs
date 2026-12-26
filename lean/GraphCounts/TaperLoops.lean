import GraphCounts.TaperPass

/-! Nest the bit loop inside the support loop. Both loops have
polynomial-size states even when run on the same tape. -/
namespace GraphCounts.BitLayer.Taper
open While While.Params Binary Mark.Joint
variable {X : Type} {C : Params X} {d t : X → ℕ} {o : X → ℕ → ℕ}

theorem run_rounds (a : C.Small d) (b : C.Small t) (g : C.Reads o)
    (p : ∀ z, t z < d z) (ok : ∀ z N, required (d z) N → o z N = query N)
    (w : C.Easy (fun z => row (d z) (t z) (beginAt (d z) (t z)))) :
    C.Easy (fun z => row (d z) (t z) (finish (d z) (t z))) := by
  simp only [← (duration _ _).2]
  apply iterate_seed (f := fun z r => row (d z) (t z) (beginAt (d z) (t z)+r))
    (rounds_small a b) (row_bound a) (fun _ _ => row_length _ _ _) w
  intro Y D u k v r h e
  exact pass (v.small a) (v.small b) r (g.pull v) (fun z => p (u z)) h (fun z => ok (u z)) e

theorem change_stage (a : C.Small d) (b : C.Small t)
    (w : C.Easy (fun z => row (d z) (t z) (finish (d z) (t z)))) :
    C.Easy (fun z => row (d z) (t z+1) (beginAt (d z) (t z+1))) := by
  have i := index_small a
  have j := b.succ.weaken a
  have r := read_row w (projection a) i
  have p := prec_small (a.weaken a) j ((begin_small a b.succ).weaken a) i
  apply pack_row a
  convert (i.lt j).choose r (r.mod (Large.shift p)) using 1
  funext z
  have c : z.2.val < d z.1 := z.2.isLt
  dsimp only
  rw [restrictTo,if_pos c]
  exact (transfer c).symm

theorem run_stages (a : C.Small d) (g : C.Reads o)
    (ok : ∀ z N, required (d z) N → o z N = query N) :
    C.Easy (fun z => row (d z) (d z) (beginAt (d z) (d z))) := by
  apply iterate_seed (f := fun z t => row (d z) t (beginAt (d z) t))
    a (row_bound a) (fun _ _ => row_length _ _ _)
  · apply pack_row a
    convert Large.const (extend a) 0 using 1
    funext z
    exact init z.2.isLt
  · intro Y D u k v r h e
    exact change_stage (v.small a) r (run_rounds (v.small a) r (g.pull v) h (fun z => ok (u z)) e)

theorem recover_layer {n : X → ℕ} (v : C.Small n) (a : C.Small d) (p : ∀ z, 1 ≤ d z)
    (g : C.Reads o) (ok : ∀ z N, required (d z) N → o z N = query N) :
    C.Large (fun z => normalized (n z) (d z)) := by
  have e := eval_large a v (read_row (run_stages a g ok))
  convert (Large.shift (a.succ.pairs.sub (pad_small a))).mul e using 1
  funext z
  rw [scale _ _ (p z)]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  have c := Finset.mem_range.mp hi
  rw [restrictTo,if_pos c,cell,if_pos c]

end GraphCounts.BitLayer.Taper
