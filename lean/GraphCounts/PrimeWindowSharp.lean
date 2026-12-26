import GraphCounts.PrimeWindowTune

/-! On the double-log scale the upper estimate differs from
the all-orders lower estimate by at most a constant times gridDim. -/
namespace GraphCounts.BitLayer.OnePass.Cut

theorem root_approx {D t k q d : ℕ} (p : 64 ≤ t) (r : t ≤ k)
    (u : k^2*t ≤ D) (v : D < (k+1)^2*t) (z : q = t/2-8) (y : d = D/2+1) :
    (D*t).sqrt ≤ 2*(q*d).sqrt+19*k ∧ (D*t).sqrt ≤ 2*d := by
  have f : (D*t).sqrt < (k+1)*t := by
    apply Nat.sqrt_lt'.mpr
    exact (Nat.mul_lt_mul_of_pos_right v (show 0 < t by omega)).trans_eq (by ring)
  have g : (k+1)*t ≤ D := by
    apply le_trans _ u
    apply Nat.mul_le_mul_right
    nlinarith
  have l : k^2*(t-17) ≤ 2*d := by
    apply (Nat.mul_le_mul_left _ (Nat.sub_le t 17)).trans
    omega
  have w : (k*(t-17))^2 ≤ 4*(q*d) := by
    rw [mul_pow,sq (t-17),← mul_assoc]
    apply (Nat.mul_le_mul_right _ l).trans
    nlinarith only [Nat.mul_le_mul_left d (show t-17 ≤ 2*q by omega)]
  have h : k*(t-17) < 2*((q*d).sqrt+1) := by
    apply (Nat.pow_lt_pow_iff_left (by decide : (2:ℕ) ≠ 0)).mp
    rw [mul_pow 2]
    exact w.trans_lt (Nat.mul_lt_mul_of_pos_left (Nat.sqrt_lt'.mp (Nat.lt_succ_self _))
      (by decide : 0 < 4))
  rw [Nat.mul_sub] at h
  rw [Nat.succ_mul] at f g
  omega

theorem saving_approx {D : ℕ} (h : 64 ≤ D.size) :
    (D*gridScale D).sqrt ≤ 2*windowGain (D/2+1) (windowCount D) + 83*gridDim D := by
  have a : 32 ≤ D.size := by omega
  have p : 64 ≤ gridScale D := by unfold gridScale; omega
  have r := (grid_threshold a).2
  obtain ⟨u,v⟩ := grid_dim_bounds (D := D) (k := gridDim D)
    (show 0 < gridScale D by omega) rfl
  have z := window_overhead (q := windowCount D) (d := D/2+1) a rfl p r v rfl rfl
  obtain ⟨x,y⟩ := root_approx (q := windowCount D) (d := D/2+1) p r u v rfl rfl
  unfold windowGain
  omega

def doubleCap (D : ℕ) :=
  4 + 3*(D.size+1) + (D/2+1-windowGain (D/2+1) (windowCount D))

theorem double_cap_approx {D : ℕ} (h : 64 ≤ D.size) :
    2*doubleCap D + (D*gridScale D).sqrt ≤ D + 90*gridDim D := by
  have a : 32 ≤ D.size := by omega
  have r := (grid_threshold a).2
  have v : D.size ≤ gridDim D := (Nat.le_add_right _ _).trans r
  have s := saving_approx h
  have l : windowGain (D/2+1) (windowCount D) ≤ D/2+1 := min_le_left _ _
  unfold doubleCap
  omega

theorem double_cap_bound {n D : ℕ} (m : ℕ) (h : 64 ≤ D.size) (v : n ≤ 2^(D+1)) :
    max (evaluate n m).2.size (calls n m) ≤ 2^(2^doubleCap D) := by
  let d := D/2+1
  have l : n ≤ 2^(2*d) := v.trans
    (Nat.pow_le_pow_right (by decide) (by unfold d; omega))
  obtain ⟨x,y⟩ := gain_windows n m d (windowCount D) l
  apply (max_le x y).trans
  have p : 2*d+3 ≤ 2^(D.size+1) := by
    rw [pow_succ']
    have := Nat.lt_size_self D
    have := Nat.lt_size.mp (show 4 < D.size by omega)
    unfold d
    omega
  apply Nat.pow_le_pow_right (by decide : 0 < 2)
  unfold doubleCap
  rw [pow_add,pow_add,Nat.mul_comm 3,pow_mul]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left p 3))

end GraphCounts.BitLayer.OnePass.Cut
