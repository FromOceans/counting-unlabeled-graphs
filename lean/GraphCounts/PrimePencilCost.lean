import GraphCounts.PrimePencilIterate

/-! At a prescribed entry, the sum of absolute contributions to the
first slice must grow at least as a negative power of the tolerance. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset Decode
open scoped Classical
noncomputable section


variable {n k : ℕ} {A B U V : SquareQ n} {a b : Fin n → ℚ} {ε : ℚ}

theorem pencil_cost (x : A = U * Matrix.diagonal a * V)
    (y : B = U * Matrix.diagonal b * V) (u : CloseId A ε) (v : CloseShift B ε)
    (p : 0 ≤ ε) (t : 16*(n:ℚ)^3*ε ≤ 1)
    {i o : Fin n} (l : rowWeight o = 0) (r : rowWeight i = 8*k) :
    1 ≤ 2 * (∑ j, |U i j * a j * V j o|) * (6*(n:ℚ)^3*ε)^k := by
  have z : 0 < n := Nat.zero_lt_of_lt o.isLt
  have q : (1:ℚ) ≤ n := by exact_mod_cast z
  have c : (n:ℚ)*ε ≤ 1/4 := by
    have e : (n:ℚ) ≤ (n:ℚ)^3 := le_self_pow₀ q (by decide)
    nlinarith only [t,mul_le_mul_of_nonneg_right e p]
  obtain ⟨P,d,g,h,m⟩ := pencil_model x y (id_rank z u p c)
  have s := pencil_squares u v p c g m
  have w : 2*k ≤ n := by unfold rowWeight at r; have := i.isLt; split at r <;> omega
  have j := track_orbit o l x u p t h (fun i j => (ratio_bounds u v p c g i j).2) (2*k) w i
  rw [if_pos (by omega : rowWeight i = 4*(2*k)),abs_le] at j
  have z' := drift_le z p t w
  have y' : (1:ℚ)/2 ≤ |orbitCol U V a d o (2*k) i| :=
    le_trans (by linarith only [j.1,z']) (le_abs_self _)
  have b' : |orbitCol U V a d o (2*k) i| ≤
      (∑ j, |U i j * a j * V j o|) * (6*(n:ℚ)^3*ε)^k := by
    unfold orbitCol
    apply (abs_sum_le_sum_abs _ _).trans
    rw [sum_mul]
    apply sum_le_sum
    intro j _
    rw [abs_mul,pow_mul,abs_of_nonneg (pow_nonneg (sq_nonneg (d j)) k)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) (s j) k) (abs_nonneg _)
  linarith only [y',b']

end
end GraphCounts.BitLayer.OnePass.Cut
