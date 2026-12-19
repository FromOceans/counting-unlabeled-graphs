import GraphCounts.LayerSamples

/-! The first reduction on ordinary single tapes. The same construction
works inside nested loops and also returns zero for infeasible cycle counts. -/
namespace GraphCounts.While.Params
open Binary Mark.Joint
variable {X : Type} {C : Params X} {n c d : X → ℕ}

theorem normalized_large (g : GraphTapePoly) (a : C.Small n) (b : C.Small d) :
    C.Large (fun z => normalized (n z) (d z)) := by
  simp only [expansion,binEval]
  have s := ((Small.const C 2).mul b).succ
  refine sum s (fun z i => (n z).choose i * coeff (d z) i) ?_
  have h := coeff_large g (b.weaken s) (fun z => z.2) (index_small s)
  simpa only [fastChoose_eq] using ((a.weaken s).choose (index_small s)).mul h

theorem weight_large (g : GraphTapePoly) (a : C.Small n) (b : C.Small d) :
    C.Large (fun z => weight (n z) (d z)) := by
  have e := ((normalized_large g a b).mul (Large.shift a.pairs)).div (Large.shift (a.mul b))
  have t (z : X) : 0 < 2^(n z*d z) := by positivity
  simpa only [scale_normalized,Nat.mul_div_cancel _ (t _)] using e

theorem A_eq (n c : ℕ) : A n c = if 0 < c-n then 0 else weight n (n-c) := by
  split
  · rename_i h
    unfold A
    apply Finset.sum_eq_zero
    intro p hp
    have := (Finset.mem_filter.mp hp).2
    have := cycles_le p
    omega
  · let v := fun j => a (query (n-c) j)
    exact (recoverA_correct n c (by omega) v (fun _ => rfl)).symm.trans
      (recoverWeight_correct n (n-c) v (fun _ => rfl))

theorem A_large (g : GraphTapePoly) (a : C.Small n) (b : C.Small c) :
    C.Large (fun z => A (n z) (c z)) := by
  have e := (b.sub a).large.branch (Large.const C 0) (weight_large g a (a.sub b))
  unfold Large
  convert e using 1
  funext z
  simp only [A_eq]
  split <;> rfl

theorem cycles_tape (g : GraphTapePoly) {n c : ℕ → ℕ}
    (a : NatPolynomial n) (b : NatPolynomial c) :
    TapePoly (fun z => (A (n z) (c z)).bits) :=
  (to_stack (A_large g (root_poly a) (root_poly b))).tape

end GraphCounts.While.Params
