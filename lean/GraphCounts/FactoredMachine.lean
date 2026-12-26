import GraphCounts.FactoredLift

/-! Recover each layer from the quotient and sum the contributions
on a polynomial-time single-tape machine. -/
namespace GraphCounts.BitLayer.Factored
open While While.Params Binary Mark.Joint Finset
variable {X : Type} {C : Params X} {d n : X → ℕ} {o : X → ℕ → ℕ}

theorem project_large {i r : X → ℕ} (a : C.Small d) (b : C.Small i) (w : C.Large r) :
    C.Large (fun z => project (d z) (i z) (r z)) := by
  simp only [project,← Nat.choose_eq_fast_choose]
  exact (((Backsolve.choose_large (a.succ.add b) a.succ).mul w).mod
    (Large.shift (rounds_small a))).div (Large.shift a)

theorem recover_layer (v : C.Small n) (a : C.Small d) (p : ∀ z, 1 ≤ d z)
    (g : C.Reads o) (ok : ∀ z N, required (d z) N → o z N = query N) :
    C.Large (fun z => normalized (n z) (d z)) := by
  have e := Backsolve.read_row (lift_easy a p g ok)
  have i := index_small a
  have j := (a.weaken a).succ.add i
  have r := project_large (a.weaken a) i (e (projection a) i)
  have c : (extend a).Large (fun z => Short.reduced (d z.1) (d z.1+1+z.2.val)) := by
    convert r using 1
    funext z
    have b : z.2.val < d z.1 := z.2.isLt
    symm
    apply project_eq b
    dsimp only
    rw [restrictTo,if_pos (by omega)]
    exact Nat.mod_modEq _ _
  have s := While.Params.sum a (fun z i => (n z).choose (d z+1+i) * Short.reduced (d z) (d z+1+i))
    ((Backsolve.choose_large (v.weaken a) j).mul c)
  convert (Large.shift a.succ.pairs).mul s using 1
  funext z
  rw [← Short.eval_eq,split_eval (p z)]
  rfl

theorem recover_weight (v : C.Small n) (a : C.Small d) (p : ∀ z, 1 ≤ d z)
    (g : C.Reads o) (ok : ∀ z N, required (d z) N → o z N = query N) :
    C.Large (fun z => weight (n z) (d z)) := by
  have r := recover_layer v a p g ok
  have e := (r.mul (Large.shift v.pairs)).div (Large.shift (v.mul a))
  simpa only [scale_normalized,Nat.mul_div_cancel _ (Nat.two_pow_pos _)] using e

theorem from_queries (v : C.Small n) (g : C.Reads o)
    (ok : ∀ z N, required (n z) N → o z N = query N) :
    C.Large (fun z => a (n z)) := by
  have p := (index_small v).succ
  have h := recover_weight (v.weaken v) p (fun _ => Nat.succ_pos _)
    (g.pull (projection v)) (by
      intro z N u
      obtain ⟨d,r,j,hd,e,b,c,t⟩ := u
      exact ok z.1 N ⟨d,r,j,hd,e.trans z.2.isLt,b,c,t⟩)
  have s := While.Params.sum v (fun x j => weight (n x) (j+1)) h
  have z : C.Large (fun x => weight (n x) 0) := by
    have e (k : ℕ) : weight k 0 = a 0 * 2^(k.choose 2) := by
      simpa [normalized_zero] using (scale_normalized k 0).symm
    simp only [e]
    exact (Large.const C _).mul (Large.shift v.pairs)
  have r : C.Large (fun x => (n x).factorial * a (n x)) := by
    simp only [grouped,sum_range_succ']
    exact s.add z
  simpa only [Nat.mul_div_cancel_left _ (Nat.factorial_pos _)] using r.div v.fact

theorem query_iff_graph :
    TapePoly (fun n => (query n).bits) ↔ GraphTapePoly := by
  have v : root.Small id := root_poly .var
  constructor
  · intro h
    have g : root.Reads (fun _ => query) := by
      intro Y D u w j b
      exact b.apply_word h.stack
    exact (to_stack (from_queries v g (fun _ _ _ => rfl))).tape
  · intro h
    have b : root.Large pairsCount := v.apply_word (scaled_iff.mpr h).stack
    exact (to_stack ((b.div (Large.shift (index_small_order v))).mod (Large.const _ 2))).tape

end GraphCounts.BitLayer.Factored
