import GraphCounts.TaperStore

/-! Generate the prediction, solve the parity system and append
one bit to every active column. -/
namespace GraphCounts.BitLayer.Taper
open While While.Params Binary Mark.Joint
variable {X : Type} {C : Params X} {d t r n : X → ℕ} {o x : X → ℕ → ℕ}

theorem eval_large (a : C.Small d) (v : C.Small n) (w : C.Reads x) :
    C.Large (fun z => evaluate (d z) (n z) (x z)) := by
  simp only [evaluate,← Nat.choose_eq_fast_choose]
  have i := index_small a
  exact While.Params.sum a (fun z j => (n z).choose (col (d z) j) * x z j)
    ((Backsolve.choose_large (v.weaken a) (col_small (a.weaken a) i)).mul (w (projection a) i))

theorem probe_reads (a : C.Small d) (b : C.Small t) (u : C.Small r) (w : C.Reads x)
    (g : C.Reads o) :
    C.Reads (fun z => probe (d z) (t z) (r z) (x z) (o z)) := by
  intro Y E f p j y
  have v := sample_small (p.small a) (p.small b) (p.small u) y
  have h := p.small ((begin_small a b).add u)
  have s := Factored.shift_small v (p.small (col_small a b))
  have k := eval_large (p.small a) v (w.pull p)
  have z := Large.const E 2
  exact ((g p v).add ((k.div (Large.shift (h.add s))).mod z)).mod z

theorem solve (a : C.Small d) (b : C.Small t) (u : C.Small r) (w : C.Reads x)
    (g : C.Reads o) (p : ∀ z, t z < d z) (v : ∀ z, r z < rounds (d z) (t z))
    (seed : ∀ z i, i < d z → x z i = cell (d z) (t z) (beginAt (d z) (t z)+r z) i)
    (ok : ∀ z N, required (d z) N → o z N = query N) :
    C.Reads (fun z => restrictTo
      (fun j => delta (d z) (t z) (beginAt (d z) (t z)+r z) j % 2) (live (d z) (t z)-1+1)) := by
  have D := (live_small a b).sub (Small.const C 1)
  have e : C.Easy (fun z => Backsolve.row (delta (d z) (t z) (beginAt (d z) (t z)+r z))
      (live (d z) (t z)-1) 1) := by
    simp only [Backsolve.row,Nat.succ_ne_zero,if_false]
    refine Backsolve.interpolate D (Small.const C 1) (offset_small a b u)
      (probe_reads a b u w g) ?_
    intro z j hj
    have l := p z
    have := live_pos l
    have c : j < live (d z) (t z) := by omega
    exact probe_ok (v z) c (ok z _ ⟨_,_,_,j,le_rfl,l,v z,c,rfl⟩) (seed z)
  exact Backsolve.read_row e

theorem pass (a : C.Small d) (b : C.Small t) (u : C.Small r) (g : C.Reads o)
    (p : ∀ z, t z < d z) (v : ∀ z, r z < rounds (d z) (t z))
    (ok : ∀ z N, required (d z) N → o z N = query N)
    (w : C.Easy (fun z => row (d z) (t z) (beginAt (d z) (t z)+r z))) :
    C.Easy (fun z => row (d z) (t z) (beginAt (d z) (t z)+(r z+1))) := by
  have e := read_row w
  have y := solve a b u e g p v (fun _ _ h => if_pos h) ok
  have i := index_small a
  have j := b.weaken a
  have l := e (projection a) i
  have m := y (projection a) (i.sub j)
  have h := ((begin_small a b).add u).weaken a
  have s := Large.shift (prec_small (a.weaken a) j h i)
  apply pack_row a
  convert (i.lt j).choose l (l.add (s.mul m)) using 1
  funext z
  have c : z.2.val < d z.1 := z.2.isLt
  dsimp only
  rw [restrictTo,if_pos c,← Nat.add_assoc,← next_cell,update]
  split
  · rfl
  · have g := live_pos (p z.1)
    rw [restrictTo]
    split
    · rfl
    · have a₁ : beginAt (d z.1) (t z.1)+r z.1 < finish (d z.1) (t z.1) := by
        have := (duration (d z.1) (t z.1)).2
        have := v z.1
        omega
      rw [quiet (show live (d z.1) (t z.1) ≤ z.2.val-t z.1 by omega) (by omega) a₁,Nat.zero_mod]

end GraphCounts.BitLayer.Taper
