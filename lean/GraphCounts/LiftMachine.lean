import GraphCounts.ShortParameters

/-! One pass per significant bit. A pass evaluates the previous
residues and interpolates the enlarged residues at fresh orders. -/
namespace GraphCounts.BitLayer.Backsolve
open While While.Params Binary Mark.Joint

def low (c : ℕ → ℕ) (D h : ℕ) := restrictTo (fun i => c i % 2^h) (D+1)

def trial (c : ℕ → ℕ) (D h x : ℕ) (o : ℕ → ℕ) (j : ℕ) :=
  binEval (low c D h) D (x+j) % 2^h + 2^h * o (x+j)

theorem trial_ok {c o : ℕ → ℕ} {D h x j : ℕ}
    (a : o (x+j) = bit (binEval c D (x+j)) h) :
    trial c D h x o j ≡ binEval c D (x+j) [MOD 2^(h+1)] := by
  have e : binEval (low c D h) D (x+j) ≡ binEval c D (x+j) [MOD 2^h] := by
    apply sum_cong
    intro i hi
    rw [low,restrictTo,if_pos hi]
    exact (Nat.mod_modEq _ _).mul_left _
  unfold trial
  rw [show _ % 2^h = _ from e,a,join_bit]
  exact Nat.mod_modEq _ _

variable {X : Type} {C : Params X} {D x h : X → ℕ} {c o : X → ℕ → ℕ}

theorem eval_large (a : C.Small D) (v : C.Small x) (w : C.Reads c) :
    C.Large (fun z => binEval (c z) (D z) (x z)) := by
  have i := index_small a.succ
  exact While.Params.sum a.succ (fun z j => (x z).choose j * c z j)
    ((choose_large (v.weaken a.succ) i).mul (w (projection a.succ) i))

theorem trial_reads (a : C.Small D) (b : C.Small h) (v : C.Small x)
    (g : C.Reads o) (w : C.Easy (fun z => row (c z) (D z) (h z))) :
    C.Reads (fun z => trial (c z) (D z) (h z) (x z) (o z)) := by
  intro Y E u p j r
  have n := (p.small v).add r
  have t := Large.shift (p.small b)
  exact ((eval_large (p.small a) n ((read_row w).pull p)).mod t).add (t.mul (g p n))

theorem pass (a : C.Small D) (b : C.Small h) (v : C.Small x)
    (g : C.Reads o) (w : C.Easy (fun z => row (c z) (D z) (h z)))
    (ok : ∀ z j, j ≤ D z → o z (x z+j) = bit (binEval (c z) (D z) (x z+j)) (h z)) :
    C.Easy (fun z => row (c z) (D z) (h z+1)) := by
  simp only [row,Nat.succ_ne_zero,if_false]
  exact interpolate a b.succ v (trial_reads a b v g w) (fun z j hj => trial_ok (ok z j hj))

end GraphCounts.BitLayer.Backsolve

namespace GraphCounts.BitLayer.Short
open While While.Params Binary Mark.Joint Backsolve
variable {X : Type} {C : Params X} {d : X → ℕ} {o : X → ℕ → ℕ}

theorem lift_easy (a : C.Small d) (p : ∀ z, 1 ≤ d z) (g : C.Reads o)
    (ok : ∀ z N, required (d z) N → o z N = query N) :
    C.Easy (fun z => row (reduced (d z)) (2*d z) (width (d z))) := by
  have D := (Small.const C 2).mul a
  have n := width_small a
  have f := row_fits (c := fun z => reduced (d z)) D n
  apply iterate_word n f (fun _ => by simp [Backsolve.row])
  have v : Preserves (extend n) (stateCtx n f) id := state_preserves n f
  have w : Preserves C (stateCtx n f) Sigma.fst := Preserves.trans (projection n) v
  have k := v.small (clock_small n)
  refine pass (w.small D) k (offset_small (w.small a) k) (g.pull w)
    (argument (stateCtx n f) none) ?_
  intro z j hj
  have u : clockIndex z < width (d z.1) := by
    have t : z.2.val < width (d z.1) := z.2.isLt
    dsimp only [clockIndex]
    omega
  exact (ok z.1 _ ⟨_,_,j,p z.1,le_rfl,u,hj,rfl⟩).trans (query_eq (p z.1) u hj)

end GraphCounts.BitLayer.Short
