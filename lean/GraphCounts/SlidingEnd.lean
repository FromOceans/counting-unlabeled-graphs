import GraphCounts.SlidingRow

/-! On the last block the recorded residues already equal the full
sample values for every d ≥ 64. A fixed finite prefix can be tabulated. -/
namespace GraphCounts.BitLayer

def finalOrigin (d : ℕ) := origin d (4*d^2)

theorem end_bound {d : ℕ} (hd : 64 ≤ d) : base (d+1) ≤ 2^(d-1) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hd
  induction k with
  | zero => decide
  | succ k ih =>
    have t : base (64+(k+1)+1) ≤ base (64+k+1)*2 := by
      unfold base
      nlinarith [Nat.zero_le (k^3),Nat.zero_le (k^4)]
    rw [show 64+(k+1)-1 = (64+k-1)+1 by omega,pow_succ]
    exact t.trans (Nat.mul_le_mul_right 2 (ih (by omega)))

theorem value_bound {d N : ℕ} (hd : 64 ≤ d) (hn : 0 < N) (hu : N < base (d+1)) :
    binEval (coeff d) (2*d) N < 2^height d := by
  rw [← expansion]
  apply lt_of_le_of_lt _ (Nat.pow_lt_pow_right (a := 2) (by decide)
    (show 4*d^2 < height d from Nat.lt_succ_self _))
  have h := estimates N hn
  apply exp_budget h (hu.le.trans (end_bound hd))
  intro p hp
  have v := h.near p
  rw [(Finset.mem_filter.mp hp).2] at v ⊢
  have e : (d-1)*(2*d) + 2*d = 2*d^2 := by
    have z : d-1+1 = d := by omega
    nlinarith [congrArg (fun k => k*(2*d)) z]
  omega

theorem final_value {d j : ℕ} (hd : 64 ≤ d) (hj : j ≤ 2*d) :
    past d (steps d) (2*d-j) = binEval (coeff d) (2*d) (finalOrigin d+j) := by
  have s : steps d = 4*d^2*span d + (2*d+1) := by
    unfold steps height
    rw [Nat.succ_mul]
    rfl
  have u : steps d-1-(2*d-j) = 4*d^2*span d+j := by omega
  have v : level d (4*d^2*span d+j) = 4*d^2 := by
    rw [level,Nat.add_comm,Nat.add_mul_div_right _ _ (span_pos d),
      Nat.div_eq_of_lt (show j < span d from Nat.lt_succ_of_le hj),Nat.zero_add]
  have b := before_next (show 4*d^2 < height d from Nat.lt_succ_self _) hj
  rw [past,if_pos (by omega),residue,u,v,← Nat.add_assoc]
  apply Nat.mod_eq_of_lt
  exact value_bound hd (by unfold base; positivity) b

theorem last_coeff {d i : ℕ} (hd : 64 ≤ d) (hi : i ≤ 2*d) :
    interpolate (finalOrigin d) (2*d) (fun j => past d (steps d) (2*d-j)) i = coeff d i :=
  interpolate_correct (fun _ hj => final_value hd hj) i hi

end GraphCounts.BitLayer
