import GraphCounts.FactoredParameters

/-! Lift the quotient one bit at a time. Only its known residues are
stored on tape. Each pass corrects the carry before interpolation. -/
namespace GraphCounts.BitLayer.Factored
open While While.Params Binary Mark.Joint Backsolve

noncomputable def trial (d h : ℕ) (o : ℕ → ℕ) (j : ℕ) :=
  appendBit (sample d h j) d h
    (binEval (Backsolve.low (quotient d) (d-1) h) (d-1) (offset d h+j) % 2^h)
    (o (sample d h j))

theorem trial_ok {o : ℕ → ℕ} {d h j : ℕ} (hd : 1 ≤ d) (a : h < rounds d)
    (b : j ≤ d-1) (ok : ∀ N, required d N → o N = query N) :
    trial d h o j ≡ binEval (quotient d) (d-1) (offset d h+j) [MOD 2^(h+1)] := by
  have l : j < d := by omega
  have e : binEval (Backsolve.low (quotient d) (d-1) h) (d-1) (offset d h+j) ≡
      binEval (quotient d) (d-1) (offset d h+j) [MOD 2^h] := by
    apply sum_cong
    intro i hi
    rw [Backsolve.low,restrictTo,if_pos hi]
    exact (Nat.mod_modEq _ _).mul_left _
  rw [trial,append_ok a l e (ok _ ⟨d,h,j,hd,le_rfl,a,l,rfl⟩)]
  exact Nat.mod_modEq _ _

variable {X : Type} {C : Params X} {d n h : X → ℕ} {o : X → ℕ → ℕ}

theorem append_large {low obs : X → ℕ} (v : C.Small n) (a : C.Small d) (b : C.Small h)
    (l : C.Large low) (r : C.Large obs) :
    C.Large (fun z => appendBit (n z) (d z) (h z) (low z) (obs z)) := by
  simp only [appendBit,← Nat.choose_eq_fast_choose]
  have t := Large.const C 2
  have m := Large.shift ((shift_small v a.succ).add b)
  have g := (((Backsolve.choose_large v a.succ).mul l).div m).mod t
  exact l.add ((Large.shift b).mul ((r.add g).mod t))

theorem trial_reads (a : C.Small d) (b : C.Small h) (g : C.Reads o)
    (w : C.Easy (fun z => Backsolve.row (quotient (d z)) (d z-1) (h z))) :
    C.Reads (fun z => trial (d z) (h z) (o z)) := by
  intro Y E u p j r
  have v := sample_small (p.small a) (p.small b) r
  have x := (p.small (offset_small a b)).add r
  have l := eval_large (p.small (a.sub (Small.const C 1))) x ((Backsolve.read_row w).pull p)
  exact append_large v (p.small a) (p.small b) (l.mod (Large.shift (p.small b))) (g p v)

theorem pass (a : C.Small d) (b : C.Small h) (g : C.Reads o)
    (w : C.Easy (fun z => Backsolve.row (quotient (d z)) (d z-1) (h z)))
    (p : ∀ z, 1 ≤ d z) (u : ∀ z, h z < rounds (d z))
    (ok : ∀ z N, required (d z) N → o z N = query N) :
    C.Easy (fun z => Backsolve.row (quotient (d z)) (d z-1) (h z+1)) := by
  simp only [Backsolve.row,Nat.succ_ne_zero,if_false]
  exact Backsolve.interpolate (a.sub (Small.const C 1)) b.succ (offset_small a b)
    (trial_reads a b g w) (fun z j hj => trial_ok (p z) (u z) hj (ok z))

theorem lift_easy (a : C.Small d) (p : ∀ z, 1 ≤ d z) (g : C.Reads o)
    (ok : ∀ z N, required (d z) N → o z N = query N) :
    C.Easy (fun z => Backsolve.row (quotient (d z)) (d z-1) (rounds (d z))) := by
  have D := a.sub (Small.const C 1)
  have n := rounds_small a
  have f := row_fits (c := fun z => quotient (d z)) D n
  apply iterate_word n f (fun _ => by simp [Backsolve.row])
  have v : Preserves (extend n) (stateCtx n f) id := state_preserves n f
  have w : Preserves C (stateCtx n f) Sigma.fst := Preserves.trans (projection n) v
  have k := v.small (clock_small n)
  refine pass (w.small a) k (g.pull w) (argument (stateCtx n f) none)
    (fun z => p z.1) ?_ (fun z => ok z.1)
  intro z
  have t : z.2.val < rounds (d z.1) := z.2.isLt
  dsimp only [clockIndex,id_eq]
  omega

end GraphCounts.BitLayer.Factored
