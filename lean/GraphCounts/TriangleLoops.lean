import GraphCounts.TriangleState

/-! Recover the actual coefficient row using two bounded loops.
All lookups refer to the dense answer track. -/
namespace GraphCounts.BitLayer.Triangle
open While While.Params Binary Mark.Joint Finset
variable {X : Type} {C : Params X} {d i h n : X → ℕ} {o x : X → ℕ → ℕ}

theorem digit_large (a : C.Small d) (b : C.Small i) (u : C.Small h) (w : C.Reads x)
    (g : C.Reads o) :
    C.Large (fun z => readDigit (d z) (i z) (h z) (x z) (o z)) := by
  have v := sample_small a b u
  have t := Taper.eval_large a v w
  have k := Large.const C 2
  have e := g (Preserves.refl C) v
  exact (active_check a b u).choose ((e.add ((t.div (Large.shift u)).mod k)).mod k)
    (Large.const C 0)

theorem advance (a : C.Small d) (b : C.Small i) (u : C.Small h) (g : C.Reads o)
    (p : ∀ z, i z < d z) (ok : ∀ z, Agrees (d z) (graphRow (d z)) (o z))
    (w : C.Easy (fun z => state (d z) (i z) (h z))) :
    C.Easy (fun z => state (d z) (i z+1) (h z)) := by
  have e := read_state w
  have m := digit_large a b u e g
  have f := (e (Preserves.refl C) b).add ((Large.shift u).mul m)
  have j := index_small a
  have r := e (projection a) j
  apply pack_state a
  convert (j.eq (b.weaken a)).choose (f.weaken a) r using 1
  funext z
  have c : z.2.val < d z.1 := z.2.isLt
  dsimp only [id_eq]
  rw [digit_ok (v := graphRow (d z.1))
    (x := restrictTo (entry (d z.1) (i z.1) (h z.1)) (d z.1)) (p z.1) (h z.1) (fits_graph _) (ok z.1) (fun _ h => if_pos h)]
  simp only [restrictTo,if_pos c,if_pos (p z.1),entry,known]
  by_cases v : z.2.val = i z.1
  · rw [if_pos v,v,if_pos (by omega),if_neg (by omega),join_bit]
  · rw [if_neg v]
    simp only [show (z.2.val < i z.1+1) = (z.2.val < i z.1) by apply propext; omega]

theorem plane (a : C.Small d) (u : C.Small h) (g : C.Reads o)
    (ok : ∀ z, Agrees (d z) (graphRow (d z)) (o z))
    (w : C.Easy (fun z => state (d z) 0 (h z))) :
    C.Easy (fun z => state (d z) 0 (h z+1)) := by
  simp only [← reset]
  apply Taper.iterate_seed (f := fun z i => state (d z) i (h z))
    a (Taper.row_bound a) (fun _ _ => state_length _ _ _) w
  intro Y D v k p b l r
  exact advance (p.small a) b (p.small u) (g.pull p) l (fun z => ok (v z)) r

theorem all_planes (a : C.Small d) (g : C.Reads o)
    (ok : ∀ z, Agrees (d z) (graphRow (d z)) (o z)) :
    C.Easy (fun z => state (d z) 0 (height (d z))) := by
  apply Taper.iterate_seed (f := fun z h => state (d z) 0 h)
    (a.poly height_poly) (Taper.row_bound a) (fun _ _ => state_length _ _ _) (start_state a)
  intro Y D v k p u _ r
  exact plane (p.small a) u (g.pull p) (fun z => ok (v z)) r

theorem recover_layer (v : C.Small n) (a : C.Small d) (p : ∀ z, 1 ≤ d z)
    (g : C.Reads o) (ok : ∀ z k, k < total (d z+1) → o z k = answer k) :
    C.Large (fun z => normalized (n z) (d z)) := by
  have e := all_planes a (lookup_reads a g) (fun z => lookup_agrees le_rfl (ok z))
  have r := Taper.eval_large a v (read_state e)
  convert (Large.shift a.succ.pairs).mul r using 1
  funext z
  rw [scale (p z)]
  congr 1
  apply sum_congr rfl
  intro i hi
  have b := mem_range.mp hi
  have l : graphRow (d z) i < 2^height (d z) :=
    (Short.reduced_bound (p z) _ (by unfold Taper.col; omega)).trans_le
      (Nat.pow_le_pow_right (by decide) (Short.width_le _))
  rw [restrictTo,if_pos b,entry,known,if_neg (by omega),Nat.mod_eq_of_lt l]

end GraphCounts.BitLayer.Triangle
