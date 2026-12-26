import GraphCounts.TrianglePacking

/-! Store one row of partial coefficients. Within a round each
entry to the left of the cursor already contains its new bit. -/
namespace GraphCounts.BitLayer.Triangle
open While While.Params Binary Stack Mark.Joint

noncomputable def entry (d i h : ℕ) := known (graphRow d) i h
noncomputable def state (d i h : ℕ) := answerBits (entry d i h) d

theorem state_length (d t h : ℕ) : (state d t h).length ≤ d*(1+2*(Taper.pad d + height d)) := by
  have u (i : ℕ) (b : i < d) : (entry d t h i).size ≤ Taper.pad d + height d := by
    apply Nat.size_le.mpr
    apply (Nat.mod_le (graphRow d i) _).trans_lt
    have := Nat.le_add_left (height d) (Taper.pad d)
    exact (Short.reduced_bound (by omega) _ (by unfold Taper.col; omega)).trans_le
      (Nat.pow_le_pow_right (by decide) ((Short.width_le d).trans this))
  change (Prefix.packed (fun i => (entry d t h i).bits) d).length ≤ _
  suffices ∀ k ≤ d, (Prefix.packed (fun i => (entry d t h i).bits) k).length ≤
      k*(1+2*(Taper.pad d + height d)) from this d le_rfl
  intro k hk
  induction k with
  | zero => simp [Prefix.packed,storeBits]
  | succ k ih =>
    rw [Prefix.packed_succ,List.length_append,payload_length,Nat.size_eq_bits_len,Nat.succ_mul k (1+2*(Taper.pad d+height d))]
    have := u k hk
    have := ih (by omega)
    omega

variable {X : Type} {C : Params X} {d n t h : X → ℕ}

theorem pack_state (a : C.Small d)
    (v : (extend a).Large (fun z => entry (d z.1) (t z.1) (h z.1) z.2.val)) :
    C.Easy (fun z => state (d z) (t z) (h z)) := by
  convert While.Params.concat a (Easy.payload v) using 1
  funext z
  exact (Taper.chunks_packed (fun i => (entry (d z) (t z) (h z) i).bits) (d z)).symm

theorem read_state (v : C.Easy (fun z => state (d z) (t z) (h z))) :
    C.Reads (fun z => restrictTo (entry (d z) (t z) (h z)) (d z)) :=
  read_dynamic (k := d) (f := fun z => entry (d z) (t z) (h z)) v

theorem reset (d h : ℕ) : state d d h = state d 0 (h+1) := by
  unfold state answerBits answerStore inputs
  congr 2
  funext i
  simp [entry,known,i.isLt]

theorem start_state (a : C.Small d) : C.Easy (fun z => state (d z) 0 0) := by
  apply pack_state a
  convert Large.const (extend a) 0 using 1
  funext z
  simp [entry,known,Nat.mod_one]

end GraphCounts.BitLayer.Triangle
