import GraphCounts.PrimeThin

/-! Convert histogram and large-part budgets into explicit powers of two. -/
namespace GraphCounts.BitLayer.OnePass.Cut

def bitBudget (L U : ℕ) := L*(U+2*((2*L+1)*U)*L+7)

theorem call_envelope (n m X U L : ℕ) (u : n/(X+1) ≤ U) (d : (bins X).card ≤ (2*L+1)*U)
    (h : (n+4).size ≤ L) :
    (evaluate n m).2.size ≤ 2^bitBudget L U ∧ calls n m ≤ 2^bitBudget L U := by
  let r := U+2*((2*L+1)*U)*L+5
  have w : widthBound n X ≤ (n+4)^r := by
    unfold widthBound r
    rw [show U+2*((2*L+1)*U)*L+5 = U+(2*((2*L+1)*U)*L+5) by omega,pow_add (n+4) U]
    apply Nat.mul_le_mul
    · exact (Nat.pow_le_pow_left (by omega : n+2 ≤ n+4) _).trans
        (Nat.pow_le_pow_right (by omega) u)
    · exact (Nat.pow_le_pow_left (by omega : n+1 ≤ n+4) _).trans
        (Nat.pow_le_pow_right (by omega)
          (Nat.add_le_add_right (Nat.mul_le_mul (Nat.mul_le_mul_left _ d) h) _))
  have q : (n+1)^2 ≤ (n+4)^r :=
    (Nat.pow_le_pow_left (by omega : n+1 ≤ n+4) _).trans
      (Nat.pow_le_pow_right (by omega) (by unfold r; omega))
  have v : (evaluate n m).2.size ≤ (n+4)^(r+1) := by
    apply (cache_size n m X).trans
    apply (Nat.add_le_add (Nat.mul_le_mul_left (n+3) w) q).trans
    rw [← Nat.succ_mul,pow_succ' (n+4) r]
  have y : (n+4)^(r+1+1) ≤ 2^bitBudget L U := by
    rw [bitBudget,pow_mul]
    exact Nat.pow_le_pow_left (Nat.size_le.mp h).le _
  refine ⟨v.trans ((Nat.pow_le_pow_right (by omega) (Nat.le_succ _)).trans y),?_⟩
  apply (calls_size n m).trans
  apply le_trans _ y
  have z : 1 ≤ (n+4)^(r+1) := Nat.pow_pos (by omega)
  rw [pow_succ _ (r+1)]
  apply (Nat.add_le_add z (Nat.mul_le_mul_right _ v)).trans
  rw [add_comm,← Nat.mul_succ]
  exact Nat.mul_le_mul_left _ (by omega)

theorem bit_simple (L U : ℕ) (a : 0 < L) (b : 0 < U) :
    bitBudget L U ≤ 14 * L^3 * U := by
  unfold bitBudget
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le a
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le b
  ring_nf
  omega

end GraphCounts.BitLayer.OnePass.Cut
