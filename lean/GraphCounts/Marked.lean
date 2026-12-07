import GraphCounts.Anchors
import GraphCounts.Reduction

/-! Clearing denominators, extracting the marked digits and undoing the
falling-factorial transform. Tail bounds are explicit integer hypotheses. -/
namespace GraphCounts.Decode
open Finset

def multiplier (d S B : ℕ) (size : ℕ → ℕ) (h b : ℕ) :=
  b.factorial * (S.factorial / (size b).factorial) * d^b * 2^(U d B - U d b + h*b)

theorem U_mono (d : ℕ) {b B : ℕ} (hb : b ≤ B) : U d b ≤ U d B :=
  Nat.add_le_add (Nat.mul_le_mul_right _ hb) (Nat.mul_le_mul_left _ (Nat.choose_le_choose _ hb))

theorem multiplier_pos {d S B h b : ℕ} {size : ℕ → ℕ} (hd : 0 < d) (hs : size b ≤ S) :
    0 < multiplier d S B size h b := by
  have hq := Nat.div_pos (Nat.factorial_le hs) (Nat.factorial_pos _)
  have hp := Nat.factorial_pos b
  unfold multiplier
  positivity

/-- The coefficient implements the rational scale W = S! 2^U(B) exactly. -/
theorem clear_multiplier {d S B h b : ℕ} {size : ℕ → ℕ} (hs : size b ≤ S) (hb : b ≤ B)
    (C : ℕ) :
    C.choose b * multiplier d S B size h b * (size b).factorial * 2^U d b =
      C.descFactorial b * S.factorial * 2^U d B * d^b * 2^(h*b) := by
  have he := Nat.div_mul_cancel (Nat.factorial_dvd_factorial hs)
  have hp : 2^(U d B - U d b + h*b) * 2^U d b = 2^U d B * 2^(h*b) := by
    rw [← Nat.pow_add,← Nat.pow_add,show U d B - U d b + h*b + U d b = U d B + h*b by
      have := U_mono d hb; omega]
  unfold multiplier
  rw [Nat.descFactorial_eq_factorial_mul_choose]
  calc
    _ = C.choose b * b.factorial * (S.factorial / (size b).factorial * (size b).factorial) *
        d^b * (2^(U d B - U d b + h*b) * 2^U d b) := by ring
    _ = _ := by rw [he,hp]; ring

def blocks (H C : ℕ) (Q : ℕ → ℕ → ℕ) :=
  List.ofFn fun i : Fin (H+1) => Q (H-i.val) C

def readBlock (H h C num den : ℕ) := (num / den / (2^C)^(H-h)) % (2^C)

/-- The two tails use a common denominator. Each is less than half a unit. -/
theorem readBlock_correct {H h C num den small large : ℕ} {Q : ℕ → ℕ → ℕ}
    (hh : h ≤ H) (fit : ∀ k ≤ H, Q k C < 2^C)
    (he : num = pack (2^C) (blocks H C Q) * den + small + large)
    (hs : 2*small < den) (hl : 2*large < den) :
    readBlock H h C num den = Q h C := by
  have hd : num / den = pack (2^C) (blocks H C Q) := by
    apply Nat.div_eq_of_lt_le
    · omega
    · rw [Nat.succ_mul]; omega
  have hf : ∀ x ∈ blocks H C Q, x < 2^C := by
    intro x hx
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    exact fit _ (by omega)
  rw [readBlock,hd,read_digit (by positivity) _ hf,blocks,List.getElem?_ofFn,
    dif_pos (show H-h < H+1 by omega)]
  simp [Nat.sub_sub_self hh]

def markedDecoder (B H x h b : ℕ) (scale : ℕ → ℕ → ℕ) (num den : ℕ → ℕ) :=
  let f := fun j => readBlock H h (x+j) (num j) (den j)
  interpolate x B f b / scale h b

/-- Recover one entry of the entire residual table from the same B+1 samples.
The input scale may be instantiated with multiplier. -/
theorem markedDecoder_correct {B H x h b : ℕ} {scale T : ℕ → ℕ → ℕ}
    {num den small large : ℕ → ℕ}
    (hh : h ≤ H) (hb : b ≤ B) (hp : 0 < scale h b)
    (fit : ∀ j ≤ B, ∀ k ≤ H, binEval (fun i => scale k i * T k i) B (x+j) < 2^(x+j))
    (he : ∀ j ≤ B, num j = pack (2^(x+j)) (blocks H (x+j)
      (fun k => binEval (fun i => scale k i * T k i) B)) * den j + small j + large j)
    (hs : ∀ j ≤ B, 2*small j < den j) (hl : ∀ j ≤ B, 2*large j < den j) :
    markedDecoder B H x h b scale num den = T h b := by
  have hq (j : ℕ) (hj : j ≤ B) :
      readBlock H h (x+j) (num j) (den j) = binEval (fun i => scale h i * T h i) B (x+j) :=
    readBlock_correct (Q := fun k => binEval (fun i => scale k i * T k i) B)
      hh (fit j hj) (he j hj) (hs j hj) (hl j hj)
  simp only [markedDecoder]
  rw [interpolate_correct (f := fun j => readBlock H h (x+j) (num j) (den j))
    (c := fun i => scale h i * T h i) hq b hb,Nat.mul_div_cancel_left _ hp]

end GraphCounts.Decode

namespace GraphCounts.Decode
open Finset

/-- Multiplying the head of the marked series by 2^(HC) places Q_H in
the units position. This checks the order independently of the decoder. -/
theorem blocks_sum (H C : ℕ) (Q : ℕ → ℕ → ℕ) :
    pack (2^C) (blocks H C Q) =
      ∑ h ∈ range (H+1), 2^((H-h)*C) * Q h C := by
  induction H with
  | zero => simp [blocks,List.ofFn_succ,pack]
  | succ H ih =>
    have hs : blocks (H+1) C Q = Q (H+1) C :: blocks H C Q := by
      unfold blocks
      rw [List.ofFn_succ]
      simp
    rw [hs,pack,ih,mul_sum,sum_range_succ _ (H+1),add_comm]
    simp only [Nat.sub_self,zero_mul,pow_zero,one_mul]
    congr 1
    apply sum_congr rfl
    intro h hh
    have he : H+1-h = 1+(H-h) := by have := mem_range.mp hh; omega
    rw [he,add_mul,one_mul,pow_add,mul_assoc]

end GraphCounts.Decode
