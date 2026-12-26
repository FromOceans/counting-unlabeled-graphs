import GraphCounts.LiftMachine

/-! Uniform graph recovery from the smaller sample set. The machine
does not need exact sample values or tables of exceptional layers. -/
namespace GraphCounts.BitLayer.Short
open While While.Params Binary Mark.Joint Finset
variable {X : Type} {C : Params X} {d n : X → ℕ} {o : X → ℕ → ℕ}

theorem recover_layer (v : C.Small n) (a : C.Small d) (p : ∀ z, 1 ≤ d z)
    (g : C.Reads o) (ok : ∀ z N, required (d z) N → o z N = query N) :
    C.Large (fun z => normalized (n z) (d z)) := by
  have e := Backsolve.read_row (lift_easy a p g ok)
  have D := (Small.const C 2).mul a
  have r := (Large.shift a.succ.pairs).mul (Backsolve.eval_large D v e)
  convert r using 1
  funext z
  rw [← eval_eq]
  congr 1
  apply sum_congr rfl
  intro i hi
  have t : i < 2*d z+1 := mem_range.mp hi
  rw [restrictTo,if_pos t,Nat.mod_eq_of_lt (reduced_bound (p z) i (by omega))]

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

end GraphCounts.BitLayer.Short
