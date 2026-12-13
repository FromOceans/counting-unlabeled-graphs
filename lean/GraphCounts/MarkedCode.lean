import GraphCounts.WeightCode

/-! Compile marked digits and the restoration formula. All scale factors
are literals. Only the selected coefficient depends on the graph prefix. -/
namespace GraphCounts.Register.Code
open Arithmetic Mark.Joint

def blockCode (p : Mark.Plan) (h : ℕ) (i : Fin (p.B+1)) : Code (Fin (p.B+1)) Unit :=
  let C := p.C i
  let k := Mark.scale C p.d p.S p.B p.H
  let den := Mark.divisor (p.N i) C p.d
  let radix := 2^C
  let offset := radix^(p.H-h)
  binary .mod (binary .div (binary .div (binary .mul (lit k) (get i))
    (lit den)) (lit offset)) (lit radix)

theorem block_model (p : Mark.Plan) (h : ℕ) (i : Fin (p.B+1)) (v : Fin (p.B+1) → ℕ) :
    (blockCode p h i).Models v (blockAt p h i (v i)) := by
  unfold blockAt blockRun blockCode
  apply Models.bin
  · apply Models.bin
    · apply Models.bin
      · apply Models.bin
        · exact ⟨rfl,Nat.zero_le _⟩
        · exact model_input _ _
      · exact ⟨rfl,Nat.zero_le _⟩
    · exact ⟨rfl,Nat.zero_le _⟩
  · exact ⟨rfl,Nat.zero_le _⟩

def restoreCode (p : Mark.Plan) (b h : ℕ) : Code (Fin (p.B+1)) Unit :=
  let m := Decode.multiplier p.d p.S p.B (Mark.sizeAt p.n p.c p.d) h b
  let a := p.n.factorial * 2^Decode.U p.d p.c
  let den := Mark.den p.n p.c p.d b h
  let y := if hb : b < p.B+1 then get ⟨b,hb⟩ else lit 0
  binary .div (binary .mul (lit a) (binary .div y (lit m))) (lit den)

theorem restore_model (p : Mark.Plan) (b h : ℕ) (hb : b ≤ p.B)
    (v : Fin (p.B+1) → ℕ) :
    (restoreCode p b h).Models v (restoreRun p b h (v ⟨b,Nat.lt_succ_of_le hb⟩)) := by
  simp only [restoreCode,dif_pos (Nat.lt_succ_of_le hb),restoreRun]
  apply Models.bin
  · apply Models.bin
    · exact ⟨rfl,Nat.zero_le _⟩
    · apply Models.bin
      · exact model_input _ _
      · exact ⟨rfl,Nat.zero_le _⟩
  · exact ⟨rfl,Nat.zero_le _⟩

def blockRow (p : Mark.Plan) (h : ℕ) := tab (p.B+1) (blockCode p h)

theorem block_row_val (p : Mark.Plan) (h : ℕ) (v : Fin (p.B+1) → ℕ) (i : Fin (p.B+1)) :
    ((blockRow p h).run v).1 i = digits p (blocks p v h) i.val := by
  rw [blockRow,tab_val,digits,dif_pos i.isLt,blocks,vector_eq]
  exact (block_model _ _ _ _).val

theorem block_row_cost (p : Mark.Plan) (h : ℕ) (v : Fin (p.B+1) → ℕ) :
    (blockRow p h).costAt v ≤ ∑ i, (blocks p v h i).2 := by
  rw [blockRow,tab_cost,blocks,vector_eq]
  exact Finset.sum_le_sum fun i _ => (block_model _ _ _ _).work

end GraphCounts.Register.Code
