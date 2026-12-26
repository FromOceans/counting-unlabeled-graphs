import GraphCounts.OracleLayer

/-! Random access implemented by a sequential scan of the supplied bit
string. The only generated instruction is a return at a unary offset. -/
namespace GraphCounts.While.Params
open Stack Binary Mark.Joint

noncomputable def clipped (k i : ℕ) := if i < k then a i else 0

def readProgram (i : ℕ) := Program.stop (Arg.back (List.replicate i ()))

def answerStore (f : ℕ → ℕ) (k : ℕ) := inputs (fun i : Fin k => f i)

def answerBits (f : ℕ → ℕ) (k : ℕ) := storeBits (answerStore f k)

def restrictTo (f : ℕ → ℕ) (k i : ℕ) := if i < k then f i else 0

variable (f : ℕ → ℕ)

theorem read_value (k i : ℕ) :
    (readProgram i).eval (answerStore f k) = (restrictTo f k i).bits := by
  rw [readProgram,Program.eval,Arg.read,fetch_eq,answerStore,inputs,restrictTo]
  by_cases h : i < k
  · simp [h]
  · rw [List.getElem?_eq_none (by simpa using Nat.le_of_not_lt h),if_neg h]
    simp

theorem read_cost (k i : ℕ) :
    serialWork (readProgram i) (answerStore f k) ≤ 10 + 6*i + 2*(answerBits f k).length := by
  have u := (load_spec (.back (List.replicate i ())) (answerStore f k)).2
  simp only [readProgram,serialWork,stopFee,Arg.space,List.length_replicate,answerBits] at u ⊢
  omega

theorem bits_bound (k : ℕ) : (graphBits k).length ≤ k * (1+2*(k*k+1)) := by
  change (Prefix.packed (fun i => (a i).bits) k).length ≤ _
  induction k with
  | zero => simp [Prefix.packed,storeBits]
  | succ k ih =>
    rw [Prefix.packed_succ,List.length_append,payload_length,Nat.size_eq_bits_len]
    have h : (a k).size ≤ k*k+1 := Nat.size_le.mpr
      (lt_of_le_of_lt (count_upper k) (Nat.pow_lt_pow_right (by decide)
        (Nat.lt_succ_of_le (Mark.choose_bits le_rfl))))
    nlinarith

variable {X : Type} {C : Params X} {k : X → ℕ}

theorem reads_table (h : C.Easy (fun z => answerBits f (k z))) :
    C.Reads (fun z => restrictTo f (k z)) := by
  intro Y D t w i b
  have input := w h
  have prog : D.Easy (fun y => (readProgram (i y)).pack) :=
    (Params.const D [false,false,false,false]).append b.offset
  obtain ⟨p,hp,u⟩ := b.bound
  obtain ⟨q,hq,v⟩ := input.length
  have cost : D.Bound (fun y => serialWork (readProgram (i y)) (answerStore f (k (t y)))) :=
    ⟨_,((NatPolynomial.const 10).add ((NatPolynomial.const 6).mul hp)).add
      ((NatPolynomial.const 2).mul hq),fun y =>
      (read_cost f _ _).trans (Nat.add_le_add (Nat.add_le_add_left
        (Nat.mul_le_mul_left 6 (u y)) 10) (Nat.mul_le_mul_left 2 (v y)))⟩
  simpa only [read_value] using execute (p := fun y => readProgram (i y))
    (s := fun y => answerStore f (k (t y))) prog input cost

theorem reads_bits (h : C.Easy (fun z => graphBits (k z))) :
    C.Reads (fun z => clipped (k z)) :=
  reads_table a h

end GraphCounts.While.Params
