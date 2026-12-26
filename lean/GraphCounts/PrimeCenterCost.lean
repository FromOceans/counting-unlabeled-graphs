import GraphCounts.PrimeCenterScale

/-! Pick the reciprocal of an integer within a factor two of the
desired scale. All products remain rational. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset Decode
open scoped Classical
noncomputable section


variable {C ε : ℚ}

theorem reciprocal_scale (b : 1 ≤ C) (p : 0 < ε) (a : ε ≤ 1) :
    ∃ δ : ℚ, 0 < δ ∧ δ ≤ 1 ∧ δ^2*C ≤ ε ∧ ε ≤ δ^2*(4*C) := by
  have c : 0 < C := by linarith
  have w : ∃ m : ℕ, C ≤ (m:ℚ)^2 * ε := by
    obtain ⟨m,h⟩ := exists_nat_gt (C/ε)
    have k := (div_lt_iff₀ p).mp h
    have l : 1 ≤ (m:ℚ) := by
      by_contra! z
      nlinarith
    exact ⟨m,k.le.trans (mul_le_mul_of_nonneg_right (by nlinarith) p.le)⟩
  let m := Nat.find w
  have u : C ≤ (m:ℚ)^2 * ε := Nat.find_spec w
  have i : 0 < m := by
    by_contra! l
    rw [show m = 0 by omega] at u
    norm_num at u
    linarith
  have j : 1 ≤ (m:ℚ) := by exact_mod_cast i
  have x : (m:ℚ)^2*ε ≤ 4*C := by
    by_cases o : m = 1
    · rw [o]; norm_num; linarith
    have two : 2 ≤ (m:ℚ) := by exact_mod_cast (show 2 ≤ m by omega)
    have q : ((m-1:ℕ):ℚ)^2*ε < C :=
      lt_of_not_ge (Nat.find_min w (show m-1 < m by omega))
    rw [Nat.cast_sub i,Nat.cast_one] at q
    have r : (m:ℚ)^2 ≤ 4*((m:ℚ)-1)^2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right r p.le]
  refine ⟨1/(m:ℚ),by positivity, (div_le_iff₀ (by positivity)).mpr (by simpa), ?_, ?_⟩
  · rw [div_pow,one_pow,div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity),mul_comm ε]
    exact u
  · rw [div_pow,one_pow,div_mul_eq_mul_div,one_mul,le_div_iff₀ (by positivity),mul_comm ε]
    exact x

end
end GraphCounts.BitLayer.OnePass.Cut
