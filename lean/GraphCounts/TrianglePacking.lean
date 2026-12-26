import GraphCounts.TriangleRanks

/-! Pack the required replies densely. The order at an ordinal and
the ordinal of a probe are both uniformly computable. -/
namespace GraphCounts.BitLayer.Triangle
open While While.Params Binary Mark.Joint Finset
open Taper (zeros)

def lookup (d : ℕ) (o : ℕ → ℕ) (N : ℕ) :=
  o (rank d (N % stride d - (d+1)) (N / stride d - page d))

theorem lookup_ok {d i : ℕ} (a : i < d) (o : ℕ → ℕ) (h : ℕ) :
    lookup d o (sample d i h) = o (rank d i h) := by
  rw [lookup,sample,Nat.add_mul_div_right _ _ (show 0 < stride d from Nat.two_pow_pos _),
    Nat.div_eq_of_lt (col_lt a),zero_add,Nat.add_sub_cancel_left,Nat.add_mul_mod_self_right,
    Nat.mod_eq_of_lt (col_lt a),Taper.col,Nat.add_sub_cancel_left]

noncomputable def answer (k : ℕ) := query (orderAt k)

theorem lookup_agrees {d n : ℕ} {o : ℕ → ℕ} (a : d ≤ n)
    (g : ∀ k < total (n+1), o k = answer k) : Agrees d (graphRow d) (lookup d o) := by
  intro i b h v
  rw [lookup_ok b,g _ (rank_lt (Nat.lt_succ_of_le a) b v),answer,order_rank b v]
  exact graph_agrees _ i b h v

def cached (d : ℕ) (starts : Array ℕ) (o : ℕ → ℕ) (N : ℕ) :=
  let i := N % stride d - (d+1)
  let h := N / stride d - page d
  o (atIdx starts i + (h - zeros d i))

theorem cached_agrees {d n : ℕ} {o : ℕ → ℕ} (a : d ≤ n)
    (g : ∀ k < total (n+1), o k = answer k) :
    Agrees d (graphRow d) (cached d (rowOf d (first d)) o) := by
  intro i b h v
  have e : sample d i h % stride d - (d+1) = i := by
    rw [sample,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (col_lt b),
      Taper.col,Nat.add_sub_cancel_left]
  rw [← lookup_agrees a g i b h v]
  simp only [cached,lookup,rank,e,read_row _ b]

def packedRow (o : ℕ → ℕ) (n d : ℕ) := rowValue (cached d (rowOf d (first d)) o) n d

def decodeSized (n size : ℕ) (v : Fin size → Bool) :=
  let o := fun k => if h : k < size then (v ⟨k,h⟩).toNat else 0
  (∑ d ∈ range (n+1), packedRow o n d * 2^(n.choose 2) / 2^(n*d)) / n.factorial

def fromAnswers (n : ℕ) (v : Fin (total (n+1)) → Bool) := decodeSized n (total (n+1)) v

theorem packed_recovery (n : ℕ) (v : Fin (total (n+1)) → Bool)
    (h : ∀ k, (v k).toNat = answer k.val) : fromAnswers n v = a n := by
  let o := fun k => if b : k < total (n+1) then (v ⟨k,b⟩).toNat else 0
  have g : ∀ k < total (n+1), o k = answer k := by
    intro k b
    rw [show o k = _ from dif_pos b]
    exact h _
  have r (d : ℕ) (b : d ≤ n) : packedRow o n d = normalized n d := by
    by_cases u : d = 0
    · subst d
      simpa only [packedRow,rowValue,if_pos rfl] using
        (layer_ok (o := query) (fun _ _ => rfl) b)
    rw [packedRow,rowValue,if_neg u,scale (by omega),Taper.evaluate,Taper.evaluate]
    congr 1
    apply sum_congr rfl
    intro i hi
    rw [row_ok (v := graphRow d) (fits_graph d) (cached_agrees b g) (mem_range.mp hi)]
  have e : (∑ d ∈ range (n+1), packedRow o n d * 2^(n.choose 2) / 2^(n*d)) =
      n.factorial * a n := by
    rw [grouped]
    apply sum_congr rfl
    intro d hd
    rw [r d (Nat.le_of_lt_succ (mem_range.mp hd)),scale_normalized,
      Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
  unfold fromAnswers decodeSized
  dsimp only
  rw [e,Nat.mul_div_cancel_left _ (Nat.factorial_pos _)]

variable {X : Type} {C : Params X} {d i h : X → ℕ} {o : X → ℕ → ℕ}

theorem zeros_small (a : C.Small d) (b : C.Small i) :
    C.Small (fun z => zeros (d z) (i z)) :=
  (((Small.const C 2).mul b.succ).sub a).pairs.add b.succ

theorem width_small (a : C.Small d) (b : C.Small i) :
    C.Small (fun z => width (d z) (i z)) :=
  (top_small a b).sub (zeros_small a b)

theorem partial_small (a : C.Small d) (b : C.Small i) :
    C.Small (fun z => ∑ j ∈ range (i z), width (d z) j) :=
  Taper.sum_small b (fun z => width (d z)) (width_small (a.weaken b) (index_small b))

theorem total_small (a : C.Small d) : C.Small (fun z => total (d z)) :=
  Taper.sum_small a (fun _ => bits) (partial_small (index_small a) (index_small a))

theorem first_small (a : C.Small d) (b : C.Small i) : C.Small (fun z => first (d z) (i z)) :=
  (total_small a).add (partial_small a b)

theorem rank_small (a : C.Small d) (b : C.Small i) (u : C.Small h) :
    C.Small (fun z => rank (d z) (i z) (h z)) :=
  (first_small a b).add (u.sub (zeros_small a b))

theorem order_small (u : C.Small h) : C.Small (fun z => orderAt (h z)) := by
  unfold orderAt
  have n := u.add (Small.const _ 2)
  apply Taper.sum_small n
  have i := index_small n
  apply Taper.sum_small i
  have k := (u.weaken n).weaken i
  have a := i.weaken i
  have b := index_small i
  have x := first_small a b
  exact Taper.pick ((x.le k).and (k.lt (first_small a b.succ)))
    (sample_small a b ((zeros_small a b).add (k.sub x))) (Small.const _ 0)

theorem lookup_reads (a : C.Small d) (g : C.Reads o) : C.Reads (fun z => lookup (d z) (o z)) := by
  intro Y D u p j w
  have b := p.small a
  have s := stride_small b
  exact g p (rank_small b ((w.mod s).sub b.succ) ((w.div s).sub (page_small b)))

end GraphCounts.BitLayer.Triangle
