import GraphCounts.PrimeWindowCover

/-! A square inequality removes the need to search the prime ranges.
It suffices to choose the number of windows q and the saving b. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset

theorem window_fits {b i d q : ℕ} (v : 0 < q) (h : i < 2*b)
    (s : b+4*q+windowFee d q ≤ (q*d).sqrt) :
    5*b+windowWidth q i*(2*b-i+windowFee d q) ≤ d := by
  let f := windowFee d q
  have a : q*windowWidth q i ≤ i+q := by
    rw [windowWidth,mul_add,mul_one]
    exact Nat.add_le_add_right (Nat.mul_div_le _ _) _
  have t := Nat.mul_le_mul_right (2*b-i+f) a
  have c : (i+q)*(2*b-i+f) ≤ (b+q+f)^2 := by
    have z : (i+q)*(2*b-i+f)+(i+q)*i = (i+q)*(2*b+f) := by
      rw [← mul_add]; congr 1; omega
    rcases le_total i b with l|l
    · obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le l
      nlinarith
    · obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le l
      nlinarith [Nat.mul_le_mul_left f (show b+r ≤ 2*b by omega)]
  apply Nat.le_of_mul_le_mul_left _ v
  apply le_trans _ (Nat.le_sqrt'.mp s)
  change q*(5*b+windowWidth q i*(2*b-i+f)) ≤ (b+4*q+f)^2
  nlinarith only [t,c,Nat.zero_le (q*f),Nat.zero_le (q*b),Nat.zero_le (q*q)]

theorem window_bins (d b q : ℕ) (v : 0 < q)
    (s : b+4*q+windowFee d q ≤ (q*d).sqrt) (u : b ≤ d) :
    (bins (2^(d-b)*2^(2*b))).card ≤ (2*(2*d+3)+1)*2^(d-b) := by
  let U := 2^(d-b)
  let k := 2*b
  let X := U*2^k
  have w : (windows U k d q).card ≤ k*U := by
    apply card_biUnion_le.trans
    apply (sum_le_card_nsmul _ _ U ?_).trans
    · simp [k]
    intro i hi
    have z : i < 2*b := mem_range.mp hi
    have a : windowWidth q i ≤ 2*d := by
      unfold windowWidth
      have := Nat.div_le_self i q
      omega
    exact moment_card (Nat.succ_pos _) v a (U := U) (k := k) (i := i)
      (filter_subset _ _) (fun _ h => (mem_filter.mp h).2)
  have z : (bigSquares X (2^k)).card ≤ X.size*U := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < 2^k by positivity)
    rw [mul_assoc]
    exact square_count X (2^k)
  have h (i : ℕ) (hi : i < k) : 2^(2*k+windowWidth q i*(k-i+windowFee d q)) ≤ U := by
    have l := window_fits v hi s
    unfold U k
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have g : X.size ≤ 2*d+3 := by
    apply Nat.size_le.mpr
    unfold X U k
    rw [← pow_add]
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  apply (card_le_card (window_cover U k d q v h (by unfold U; positivity))).trans
  apply (card_union_le _ _).trans
  apply (Nat.add_le_add (card_union_le _ _) w).trans
  rw [show (Icc 1 U).card = U by simp]
  apply (Nat.add_le_add_right (Nat.add_le_add_left z U) _).trans
  change U + X.size*U + k*U ≤ (2*(2*d+3)+1)*U
  rw [show U + X.size*U + k*U = (1+X.size+k)*U by ring]
  exact Nat.mul_le_mul_right _ (by unfold k; omega)

theorem window_bound (n m d b q : ℕ)
    (v : n ≤ 2^(2*d)) (u : b ≤ d) (p : 0 < q)
    (s : b+4*q+windowFee d q ≤ (q*d).sqrt) :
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
  obtain ⟨p,q⟩ := call_envelope n m X U L y (window_bins d b q p s u)
    (Nat.size_le.mpr (by omega))
  have t : 2^bitBudget L U ≤ limit d b :=
    Nat.pow_le_pow_right (by decide) (bit_simple L U (by unfold L; omega) (by unfold U; positivity))
  exact ⟨p.trans t,q.trans t⟩

end GraphCounts.BitLayer.OnePass.Cut
