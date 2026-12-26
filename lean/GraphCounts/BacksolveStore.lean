import GraphCounts.ModularBacksolve
import GraphCounts.BitHistory

/-! Store coefficients in increasing order, prepending a new
coefficient at every step. The partial rows contain residues only. -/
namespace GraphCounts.BitLayer.Backsolve
open While While.Params Stack Binary Mark.Joint

def entries (c : ℕ → ℕ) (D h t i : ℕ) := c (D+1-t+i) % 2^h

def table (c : ℕ → ℕ) (D h t : ℕ) := answerBits (entries c D h t) t

theorem empty (c : ℕ → ℕ) (D h : ℕ) : table c D h 0 = [] := by
  simp [table,answerBits,answerStore,inputs,storeBits]

theorem prepend (c : ℕ → ℕ) (D h t : ℕ) (a : t ≤ D) :
    table c D h (t+1) = payload (c (D-t) % 2^h).bits ++ table c D h t := by
  unfold table answerBits answerStore inputs
  rw [List.ofFn_succ,storeBits]
  simp only [entries,Fin.val_zero,Nat.add_sub_add_right,Nat.add_zero,Fin.val_succ]
  congr 3
  funext i
  rw [show D-t+(i.val+1) = D+1-t+i.val by omega]

theorem table_length (c : ℕ → ℕ) (D h t : ℕ) (a : t ≤ D+1) :
    (table c D h t).length ≤ t*(1+2*h) := by
  induction t with
  | zero => simp [empty]
  | succ t ih =>
    have s : (c (D-t) % 2^h).size ≤ h := Nat.size_le.mpr (Nat.mod_lt _ (Nat.two_pow_pos _))
    rw [prepend _ _ _ _ (by omega),List.length_append,payload_length,Nat.size_eq_bits_len,
      Nat.succ_mul t (1+2*h)]
    have := ih (by omega)
    omega

def row (c : ℕ → ℕ) (D h : ℕ) := if h = 0 then [] else table c D h (D+1)

theorem row_length (c : ℕ → ℕ) (D h : ℕ) :
    (row c D h).length ≤ (D+1)*(1+2*h) := by
  unfold row
  split
  · exact Nat.zero_le _
  · exact table_length _ _ _ _ le_rfl

theorem row_read (c : ℕ → ℕ) (D h : ℕ) :
    row c D h = answerBits (fun i => c i % 2^h) (if h = 0 then 0 else D+1) := by
  by_cases b : h = 0
  · simp [row,b,answerBits,answerStore,inputs,storeBits]
  · simp only [row,if_neg b,table]
    congr 1
    funext i
    simp [entries]

variable {X : Type} {C : Params X} {D t h : X → ℕ} {c : X → ℕ → ℕ}

theorem table_fits (a : C.Small D) (b : C.Small h) :
    FitsLoop a.succ (fun z => table (c z) (D z) (h z)) := by
  have w := a.succ.mul ((Small.const C 1).add ((Small.const C 2).mul b))
  obtain ⟨r,p,e⟩ := (w.weaken a.succ).bound
  refine ⟨r,p,fun z => ?_⟩
  have u : clockIndex z ≤ D z.1+1 := Nat.sub_le _ _
  exact (table_length _ _ _ _ u).trans ((Nat.mul_le_mul_right _ u).trans (e z))

theorem row_fits (a : C.Small D) (b : C.Small h) :
    FitsLoop b (fun z => row (c z) (D z)) := by
  have w := a.succ.mul ((Small.const C 1).add ((Small.const C 2).mul b))
  obtain ⟨r,p,e⟩ := (w.weaken b).bound
  refine ⟨r,p,fun z => ?_⟩
  have u : clockIndex z ≤ h z.1 := Nat.sub_le _ _
  exact (row_length _ _ _).trans ((Nat.mul_le_mul_left _
    (Nat.add_le_add_left (Nat.mul_le_mul_left 2 u) 1)).trans (e z))

theorem read_row (a : C.Easy (fun z => row (c z) (D z) (h z))) :
    C.Reads (fun z => restrictTo (fun i => c z i % 2^h z) (D z+1)) := by
  simp only [row_read] at a
  have v := read_dynamic (f := fun z i => c z i % 2^h z)
    (k := fun z => if h z = 0 then 0 else D z+1) a
  convert v using 1
  funext z i
  by_cases b : h z = 0 <;> simp [b,restrictTo,Nat.mod_one]

end GraphCounts.BitLayer.Backsolve
