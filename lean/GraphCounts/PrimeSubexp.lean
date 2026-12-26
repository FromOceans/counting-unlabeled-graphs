import GraphCounts.PrimeBitBound

/-! A finite bound below the partition scale. The input lies below
2^(2d), and any b with 4b²+5b ≤ d yields a saving of 2^b
up to a cubic factor in the bit length. -/
namespace GraphCounts.BitLayer.OnePass.Cut

def limit (d b : ℕ) := 2^(14*(2*d+3)^3 * 2^(d-b))

theorem subexp (n m d b : ℕ) (v : n ≤ 2^(2*d)) (a : 4*b^2+5*b ≤ d) :
    (evaluate n m).2.size ≤ limit d b ∧ calls n m ≤ limit d b := by
  let U := 2^(d-b)
  let X := U*2^(2*b)
  let L := 2*d+3
  have z : (2^(2*b))^(2*b+2) ≤ U := by
    rw [← pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    have : 2*b*(2*b+2)+b ≤ d := by nlinarith
    omega
  have h : U*X = 2^(2*d) := by
    unfold X U
    rw [← pow_add,← pow_add]
    congr 1
    omega
  have y : n/(X+1) ≤ U := by
    apply (Nat.div_le_div_left (Nat.le_succ X) (by unfold X U; positivity)).trans
    apply (Nat.div_le_div_right v).trans
    rw [← h,Nat.mul_div_cancel _ (by unfold X U; positivity)]
  have j : 2^(2*d)+4 < 2^L := by
    unfold L
    rw [pow_add]
    have : 0 < (2:ℕ)^(2*d) := by positivity
    omega
  have r : X.size ≤ L :=
    Nat.size_le.mpr (lt_of_le_of_lt ((Nat.le_mul_of_pos_left X
      (show 0 < U by unfold U; positivity)).trans_eq h) (by omega))
  have w : (bins X).card ≤ (2*L+1)*U := (bins_bound U (2*b) z).trans
    (Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ r) _))
  obtain ⟨p,q⟩ := call_envelope n m X U L y w (Nat.size_le.mpr (by omega))
  have t : 2^bitBudget L U ≤ limit d b :=
    Nat.pow_le_pow_right (by decide) (bit_simple L U (by unfold L; omega) (by unfold U; positivity))
  exact ⟨p.trans t,q.trans t⟩

def halfBits (n : ℕ) := (n.size+1)/2
def saving (n : ℕ) := (halfBits n).sqrt/3

theorem automatic_bound (n m : ℕ) :
    (evaluate n m).2.size ≤ limit (halfBits n) (saving n) ∧
      calls n m ≤ limit (halfBits n) (saving n) := by
  apply subexp
  · exact (Nat.lt_size_self n).le.trans (Nat.pow_le_pow_right (by decide)
      (by unfold halfBits; omega))
  · let d := halfBits n
    have u : 3*saving n ≤ d.sqrt := by unfold saving d; omega
    have z := (Nat.mul_le_mul u u).trans (Nat.sqrt_le d)
    have w : saving n ≤ (saving n)^2 := Nat.le_self_pow (by decide) _
    change _ ≤ d
    nlinarith

end GraphCounts.BitLayer.OnePass.Cut
