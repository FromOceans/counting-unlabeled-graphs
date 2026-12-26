import GraphCounts.PrimePencilTrace

/-! Follow a single column through successive approximate shifts.
The perturbations add since the ideal shift selects at most one entry. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset Decode
open scoped Classical
noncomputable section


variable {n : ℕ} {A B U V P : SquareQ n} {a d : Fin n → ℚ} {ε : ℚ}

def orbitCol (U V : SquareQ n) (a d : Fin n → ℚ) (o : Fin n) (k : ℕ) (i : Fin n) : ℚ :=
  ∑ j, U i j * a j * V j o * d j ^ k

theorem orbit_start (x : A = U * Matrix.diagonal a * V) (d : Fin n → ℚ) (o i : Fin n) :
    orbitCol U V a d o 0 i = A i o := by
  rw [x,Matrix.mul_apply]
  simp only [orbitCol,pow_zero,mul_one,Matrix.mul_diagonal]

theorem orbit_step (e : P*U = U*Matrix.diagonal d) (V : SquareQ n) (a : Fin n → ℚ)
    (o i : Fin n) (k : ℕ) :
    orbitCol U V a d o (k+1) i = ∑ j, P i j * orbitCol U V a d o k j := by
  simp only [orbitCol,mul_sum]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro j _
  have t := congrArg (fun M : SquareQ n => M i j) e
  change (P*U) i j = (U*Matrix.diagonal d) i j at t
  rw [Matrix.mul_apply,Matrix.mul_diagonal] at t
  calc
    _ = (U i j*d j)*(a j*V j o*d j^k) := by rw [pow_succ]; ring
    _ = _ := by
      rw [← t,sum_mul]
      apply sum_congr rfl
      intro l _
      ring

def drift (n k : ℕ) (ε : ℚ) := ε + k * (6*(n:ℚ)^2*ε)

theorem drift_le {k : ℕ} (v : 0 < n) (p : 0 ≤ ε) (t : 16*(n:ℚ)^3*ε ≤ 1)
    (w : k ≤ n) : drift n k ε ≤ 1/2 := by
  have z : (1:ℚ) ≤ n := by exact_mod_cast v
  have c : (1:ℚ) ≤ (n:ℚ)^3 := one_le_pow₀ z
  have b := mul_le_mul_of_nonneg_right (show (k:ℚ) ≤ n by exact_mod_cast w)
    (by positivity : 0 ≤ 6*(n:ℚ)^2*ε)
  unfold drift
  nlinarith only [b,t,mul_le_mul_of_nonneg_right c p,p]

theorem track_orbit (o : Fin n) (l : rowWeight o = 0)
    (x : A = U * Matrix.diagonal a * V) (y : CloseId A ε) (p : 0 ≤ ε)
    (t : 16*(n:ℚ)^3*ε ≤ 1) (e : P*U = U*Matrix.diagonal d)
    (b : ∀ i j, |P i j - shiftFour i j| ≤ 3*n*ε) (k : ℕ) (w : k ≤ n) (i : Fin n) :
    |orbitCol U V a d o k i - (if rowWeight i = 4*k then 1 else 0)| ≤ drift n k ε := by
  induction k generalizing i with
  | zero =>
    have h : rowWeight i = 0 ↔ i = o := by rw [← l]; exact row_inj.eq_iff
    simpa only [orbit_start x,mul_zero,h,drift,Nat.cast_zero,zero_mul,add_zero] using
      (show |orbitCol U V a d o 0 i - (if i = o then 1 else 0)| ≤ ε by
        rw [orbit_start x]; exact y _ _)
  | succ k ih =>
    let X := orbitCol U V a d o k
    have u := drift_le (Nat.zero_lt_of_lt o.isLt) p t (show k ≤ n by omega)
    have z (j) := ih (by omega : k ≤ n) j
    have f (j) : |X j| ≤ 2 := by
      have r := abs_le.mp (z j)
      unfold X
      rw [abs_le]
      split at r <;> constructor <;> linarith
    have m : |(∑ j, P i j * X j) - ∑ j, shiftFour i j * X j| ≤
        n*(3*n*ε*2) := by
      rw [← sum_sub_distrib]
      apply sum_abs_cap
      intro j
      dsimp only
      rw [← sub_mul,abs_mul]
      exact mul_le_mul (b i j) (f j) (abs_nonneg _) (by positivity)
    have r := shift_step i k X (by unfold drift; positivity : 0 ≤ drift n k ε) z
    rw [orbit_step e]
    apply (abs_sub_le _ (∑ j, shiftFour i j * X j) _).trans
    apply (add_le_add m r).trans
    unfold drift
    push_cast
    exact le_of_eq (by ring)

end
end GraphCounts.BitLayer.OnePass.Cut
