import GraphCounts.PrimeStrata

/-! A finite certificate. Only the cutoff and small factorial
inequalities have to be checked for a given input bit length. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset

def Sufficient (d b : ℕ) (r : ℕ → ℕ) :=
  ∀ i < 2*b, 5*b+(i+1)*r i ≤ d ∧
    2^(2*b-i)*(4*(i+1).size+1)^(r i) ≤ (r i).factorial

theorem stratum_bound (U k i r : ℕ)
    (a : 2^(k-i)*(4*(i+1).size+1)^r ≤ r.factorial) :
    (rich (U*2^(k-i)) (2^(i+1)) r).card ≤ U := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.factorial_pos r)
  apply (factorial_bound _ _ _).trans
  apply le_trans _ (Nat.mul_le_mul_right _ a)
  exact le_of_eq (by ring)

theorem certified_bins (d b : ℕ) (r : ℕ → ℕ) (s : Sufficient d b r) (u : b ≤ d) :
    (bins (2^(d-b)*2^(2*b))).card ≤ (2*(2*d+3)+1)*2^(d-b) := by
  let U := 2^(d-b)
  let k := 2*b
  let X := U*2^k
  have w : (strata U k r).card ≤ k*U := by
    apply card_biUnion_le.trans
    apply (sum_le_card_nsmul _ _ U (fun i hi =>
      stratum_bound U k i (r i) (s i (mem_range.mp hi)).2)).trans
    simp [k]
  have z : (bigSquares X (2^k)).card ≤ X.size*U := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < 2^k by positivity)
    rw [mul_assoc]
    exact square_count X (2^k)
  have h (i : ℕ) (hi : i < k) : 2^(2*k+(i+1)*r i) ≤ U := by
    have l := (s i hi).1
    unfold U k
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have g : X.size ≤ 2*d+3 := by
    apply Nat.size_le.mpr
    unfold X U k
    rw [← pow_add]
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  apply (card_le_card (strata_cover U k r h (by unfold U; positivity))).trans
  apply (card_union_le _ _).trans
  apply (Nat.add_le_add (card_union_le _ _) w).trans
  rw [show (Icc 1 U).card = U by simp]
  apply (Nat.add_le_add_right (Nat.add_le_add_left z U) _).trans
  change U + X.size*U + k*U ≤ (2*(2*d+3)+1)*U
  rw [show U + X.size*U + k*U = (1+X.size+k)*U by ring]
  exact Nat.mul_le_mul_right _ (by unfold k; omega)

theorem certified_bound (n m d b : ℕ) (r : ℕ → ℕ)
    (v : n ≤ 2^(2*d)) (u : b ≤ d) (s : Sufficient d b r) :
    (evaluate n m).2.size ≤ limit d b ∧ calls n m ≤ limit d b := by
  let U := 2^(d-b)
  let X := U*2^(2*b)
  let L := 2*d+3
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
  obtain ⟨p,q⟩ := call_envelope n m X U L y (certified_bins d b r s u)
    (Nat.size_le.mpr (by omega))
  have t : 2^bitBudget L U ≤ limit d b :=
    Nat.pow_le_pow_right (by decide) (bit_simple L U (by unfold L; omega) (by unfold U; positivity))
  exact ⟨p.trans t,q.trans t⟩

end GraphCounts.BitLayer.OnePass.Cut
