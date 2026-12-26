import GraphCounts.SlidingEnd
import GraphCounts.AnswerLookup
import GraphCounts.CarryContext

/-! A self-delimiting history of successive residues. The bound counts
all retained entries and includes the length tags. -/
namespace GraphCounts.BitLayer
open While While.Params Stack Binary Mark.Joint

noncomputable def history (d t : ℕ) :=
  While.Params.answerBits (fun i => residue d (t-1-i)) t

theorem empty_history (d : ℕ) : history d 0 = [] := by
  simp [history,While.Params.answerBits,answerStore,inputs,storeBits]

theorem push_history (d t : ℕ) :
    history d (t+1) = payload (residue d t).bits ++ history d t := by
  unfold history While.Params.answerBits answerStore inputs
  rw [List.ofFn_succ,storeBits]
  simp only [Fin.val_zero,Nat.add_sub_cancel,Nat.sub_zero,Fin.val_succ]
  congr 3
  funext i
  rw [show t-(i.val+1) = t-1-i by omega]

theorem history_bound (d : ℕ) {t : ℕ} (ht : t ≤ steps d) :
    (history d t).length ≤ t*(1+2*height d) := by
  induction t with
  | zero => simp [empty_history]
  | succ t ih =>
    have s : (residue d t).size ≤ height d := Nat.size_le.mpr
      ((Nat.mod_lt _ (Nat.two_pow_pos _)).trans_le
        (Nat.pow_le_pow_right (by decide) (show level d t+1 ≤ height d from level_lt ht)))
    rw [push_history,List.length_append,payload_length,Nat.size_eq_bits_len,
      Nat.succ_mul t (1+2*height d)]
    have := ih (by omega)
    omega

variable {X : Type} {C : Params X} {k d : X → ℕ}

theorem read_dynamic {f : X → ℕ → ℕ}
    (h : C.Easy (fun z => answerBits (f z) (k z))) :
    C.Reads (fun z => restrictTo (f z) (k z)) := by
  intro Y D t w i b
  have input := w h
  have prog : D.Easy (fun y => (readProgram (i y)).pack) :=
    (Params.const D [false,false,false,false]).append b.offset
  obtain ⟨p,hp,u⟩ := b.bound
  obtain ⟨q,hq,v⟩ := input.length
  have cost : D.Bound (fun y => serialWork (readProgram (i y)) (answerStore (f (t y)) (k (t y)))) :=
    ⟨_,((NatPolynomial.const 10).add ((NatPolynomial.const 6).mul hp)).add
      ((NatPolynomial.const 2).mul hq),fun y =>
      (read_cost (f (t y)) _ _).trans (Nat.add_le_add (Nat.add_le_add_left
        (Nat.mul_le_mul_left 6 (u y)) 10) (Nat.mul_le_mul_left 2 (v y)))⟩
  simpa only [read_value] using execute (p := fun y => readProgram (i y))
    (s := fun y => answerStore (f (t y)) (k (t y))) prog input cost


theorem read_history (h : C.Easy (fun z => history (d z) (k z))) :
    C.Reads (fun z => past (d z) (k z)) :=
  read_dynamic (f := fun z i => residue (d z) (k z-1-i)) (k := k) h

end GraphCounts.BitLayer
