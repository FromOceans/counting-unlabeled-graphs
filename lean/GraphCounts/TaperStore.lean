import GraphCounts.TaperParameters

/-! Packed rows and a seeded loop. The first iteration can read an
already computed input row. Each subsequent row replaces its predecessor. -/
namespace GraphCounts.BitLayer.Taper
open While While.Params Binary Stack Mark.Joint

noncomputable def row (d t h : ℕ) := answerBits (cell d t h) d

theorem chunks_packed (f : ℕ → Word) (k : ℕ) :
    Batch.chunks (fun i : Fin k => payload (f i.val)) = Prefix.packed f k := by
  induction k with
  | zero => simp [Batch.chunks,Prefix.packed,storeBits]
  | succ k ih =>
    rw [Batch.chunks_succ,Prefix.packed_succ]
    simp only [Fin.coe_castSucc,Fin.val_last,ih]

theorem row_length (d t h : ℕ) : (row d t h).length ≤ d*(1+2*(pad d + height d)) := by
  have u (i : ℕ) (b : i < d) : (cell d t h i).size ≤ pad d + height d := by
    apply Nat.size_le.mpr
    have e : cell d t h i ≤ value d i := by
      unfold cell
      split
      · exact le_rfl
      · exact Nat.mod_le _ _
    apply e.trans_lt
    rw [value,pow_add]
    apply Nat.mul_lt_mul_of_pos_left _ (Nat.two_pow_pos _)
    exact (Short.reduced_bound (by omega) _ (by unfold col; omega)).trans_le
      (Nat.pow_le_pow_right (by decide) (Short.width_le d))
  change (Prefix.packed (fun i => (cell d t h i).bits) d).length ≤ _
  suffices ∀ k ≤ d, (Prefix.packed (fun i => (cell d t h i).bits) k).length ≤
      k*(1+2*(pad d + height d)) from this d le_rfl
  intro k hk
  induction k with
  | zero => simp [Prefix.packed,storeBits]
  | succ k ih =>
    rw [Prefix.packed_succ,List.length_append,payload_length,Nat.size_eq_bits_len,Nat.succ_mul k (1+2*(pad d+height d))]
    have := u k hk
    have := ih (by omega)
    omega

variable {X : Type} {C : Params X} {d n t h : X → ℕ}

theorem pack_row (a : C.Small d)
    (v : (extend a).Large (fun z => cell (d z.1) (t z.1) (h z.1) z.2.val)) :
    C.Easy (fun z => row (d z) (t z) (h z)) := by
  convert While.Params.concat a (Easy.payload v) using 1
  funext z
  exact (chunks_packed (fun i => (cell (d z) (t z) (h z) i).bits) (d z)).symm

theorem read_row (v : C.Easy (fun z => row (d z) (t z) (h z))) :
    C.Reads (fun z => restrictTo (cell (d z) (t z) (h z)) (d z)) :=
  read_dynamic (k := d) (f := fun z => cell (d z) (t z) (h z)) v

theorem row_bound (a : C.Small d) :
    C.Small (fun z => d z*(1+2*(pad (d z)+height (d z)))) :=
  a.mul ((Small.const C 1).add ((Small.const C 2).mul ((pad_small a).add (a.poly height_poly))))

theorem iterate_seed {f : X → ℕ → Word} (a : C.Small n) (v : C.Small d)
    (b : ∀ x i, (f x i).length ≤ d x) (e : C.Easy (fun x => f x 0))
    (step : ∀ {Y : Type} {D : Params Y} {u : Y → X} {k : Y → ℕ},
      Preserves C D u → D.Small k → (∀ z, k z < n (u z)) →
      D.Easy (fun z => f (u z) (k z)) → D.Easy (fun z => f (u z) (k z+1))) :
    C.Easy (fun x => f x (n x)) := by
  let w (x : X) (i : ℕ) := if 0 < i then f x i else []
  have fit : FitsLoop a w := by
    obtain ⟨q,p,r⟩ := (v.weaken a).bound
    refine ⟨q,p,fun z => ?_⟩
    apply le_trans _ (r z)
    dsimp only [w]
    split
    · exact b _ _
    · exact Nat.zero_le _
  have run : C.Easy (fun x => w x (n x)) := by
    apply iterate_word a fit (fun _ => rfl)
    have g : Preserves (extend a) (stateCtx a fit) id := state_preserves a fit
    have p : Preserves C (stateCtx a fit) Sigma.fst := Preserves.trans (projection a) g
    have k := g.small (clock_small a)
    simp only [w,Nat.succ_pos,if_true]
    apply step p k
    · intro z
      have t : z.2.val < n z.1 := z.2.isLt
      dsimp only [clockIndex,id_eq]
      omega
    · convert k.large.branch (argument (stateCtx a fit) none) (p e) using 1
      funext z
      change f z.1 (clockIndex z) = if 0 < clockIndex z then w z.1 (clockIndex z) else f z.1 0
      by_cases h : 0 < clockIndex z
      · simp [w,h]
      · rw [if_neg h,show clockIndex z = 0 by omega]
  convert a.large.branch run e using 1
  funext z
  by_cases h : 0 < n z
  · simp [w,h]
  · rw [if_neg h,show n z = 0 by omega]

end GraphCounts.BitLayer.Taper
