import GraphCounts.TaperDecode

/-! Bounds for uniform generation of the shrinking blocks. Unary
summation is concatenation, including for the nested selector. -/
namespace GraphCounts.BitLayer.Taper
open While While.Params Binary Mark.Joint Finset Call
variable {X : Type} {C : Params X} {d t r j n : X → ℕ}

theorem chunks_sum (k : ℕ) (f : ℕ → ℕ) :
    Batch.chunks (fun i : Fin k => unary (f i.val)) = unary (∑ i ∈ range k, f i) := by
  induction k with
  | zero => simp [Batch.chunks,unary]
  | succ k ih =>
    rw [Batch.chunks_succ,sum_range_succ]
    simp only [Fin.coe_castSucc,Fin.val_last,ih]
    simp only [unary,List.replicate_add]

theorem sum_small (a : C.Small d) (f : X → ℕ → ℕ)
    (b : (extend a).Small (fun z => f z.1 z.2.val)) :
    C.Small (fun z => ∑ i ∈ range (d z), f z i) := by
  unfold Params.Small
  convert While.Params.concat a b using 1
  funext z
  exact (chunks_sum _ _).symm

theorem pick {p : X → Prop} [∀ z, Decidable (p z)] (e : C.Checks p)
    (a : C.Small d) (b : C.Small t) : C.Small (fun z => if p z then d z else t z) := by
  apply (e.choose a.large b.large).small (a.add b)
  intro z
  split <;> omega

theorem pad_small (a : C.Small d) : C.Small (fun z => pad (d z)) :=
  (Short.size_small ((Small.const C 2).mul a)).sub (Small.const C 1)

theorem begin_small (a : C.Small d) (b : C.Small t) : C.Small (fun z => beginAt (d z) (t z)) := by
  have m := Short.size_small a
  have s := ((a.add (Small.const C 4)).div (Small.const C 2)).add m
  have z := Small.const C 0
  exact pick (b.eq z) z ((((m.mul a).add a).succ).add (s.mul b))

theorem rounds_small (a : C.Small d) (b : C.Small t) : C.Small (fun z => rounds (d z) (t z)) :=
  ((begin_small a b.succ).add (pad_small a)).sub (begin_small a b)

theorem live_small (a : C.Small d) (b : C.Small t) : C.Small (fun z => live (d z) (t z)) := by
  have s := a.sub b
  have i := ((b.weaken s).add (index_small s)).succ
  have u := (((Small.const _ 2).mul i).sub (a.weaken s)).pairs.add i
  exact count_below s (fun z j => zeros (d z) (t z+j) < finish (d z) (t z))
    (u.lt (((begin_small a b.succ).add (pad_small a)).weaken s))

theorem prefix_small (a : C.Small d) (b : C.Small t) :
    C.Small (fun z => ∑ i ∈ range (t z), rounds (d z) i * live (d z) i) := by
  have u := a.weaken b
  have i := index_small b
  exact sum_small b (fun z i => rounds (d z) i * live (d z) i) ((rounds_small u i).mul (live_small u i))

theorem cost_small (a : C.Small d) : C.Small (fun z => cost (d z)) :=
  prefix_small a a

theorem start_small (a : C.Small d) : C.Small (fun z => firstOrder (d z)) :=
  (a.poly ((NatPolynomial.const 64).mul (NatPolynomial.var.add (.const 1)).square)).add
    (sum_small a (fun _ => cost) (cost_small (index_small a)))

theorem block_small (a : C.Small d) (b : C.Small t) : C.Small (fun z => block (d z) (t z)) :=
  (start_small a).add (prefix_small a b)

theorem col_small (a : C.Small d) (b : C.Small t) : C.Small (fun z => col (d z) (t z)) :=
  a.succ.add b

theorem offset_small (a : C.Small d) (b : C.Small t) (u : C.Small r) :
    C.Small (fun z => offset (d z) (t z) (r z)) :=
  ((block_small a b).add (u.mul (live_small a b))).sub (col_small a b)

theorem sample_small (a : C.Small d) (b : C.Small t) (u : C.Small r) (v : C.Small j) :
    C.Small (fun z => sample (d z) (t z) (r z) (j z)) :=
  ((block_small a b).add (u.mul (live_small a b))).add v

theorem prec_small (a : C.Small d) (b : C.Small t) (u : C.Small r) (v : C.Small j) :
    C.Small (fun z => prec (d z) (t z) (r z) (j z)) :=
  u.add (Factored.shift_small (col_small a v) (col_small a b))

theorem index_small_order (v : C.Small n) : C.Small (fun z => index (n z)) := by
  unfold index
  apply sum_small v.succ
  have i := index_small v.succ
  apply sum_small i
  have N := (v.weaken v.succ).weaken i
  have a := i.weaken i
  have b := index_small i
  have x := block_small a b
  have y := block_small a b.succ
  have r := (N.sub x).div (live_small a b)
  have h := (begin_small a b).add r
  exact pick ((x.le N).and (N.lt y)) ((N.pairs.sub (N.mul a)).add
    ((a.succ.pairs.sub (pad_small a)).add (h.add (Factored.shift_small N (col_small a b)))))
    (Small.const _ 0)

theorem selector_tape : TapePoly (fun n => Call.unary (index n)) :=
  (to_stack (index_small_order (root_poly .var))).tape

end GraphCounts.BitLayer.Taper
