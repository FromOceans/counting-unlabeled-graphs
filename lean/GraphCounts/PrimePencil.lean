import GraphCounts.PrimeBorderRank
import Mathlib.LinearAlgebra.Matrix.Trace

/-! Two slices of a length-n product expansion. An invertible first
slice turns their ratio into a matrix similar to a rational diagonal. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset Decode
open scoped Classical
noncomputable section


abbrev SquareQ (n : ℕ) := Matrix (Fin n) (Fin n) ℚ

variable {n : ℕ} {A B U V : SquareQ n} {a b : Fin n → ℚ}

theorem square_right_inverse (h : Fintype.card (Fin n) ≤ A.rank) :
    ∃ H, A*H = 1 := by
  have f : Function.Surjective A.mulVecLin := by
    apply LinearMap.range_eq_top.mp
    apply Submodule.eq_top_of_finrank_eq
    rw [Module.finrank_pi]
    exact le_antisymm A.rank_le_card_width h
  choose g y using fun j : Fin n => f (fun i => (1 : SquareQ n) i j)
  refine ⟨Matrix.of fun i j => g j i,?_⟩
  ext i j
  exact congrFun (y j) i

theorem pencil_model (x : A = U * Matrix.diagonal a * V)
    (y : B = U * Matrix.diagonal b * V) (h : Fintype.card (Fin n) ≤ A.rank) :
    ∃ (P : SquareQ n) (d : Fin n → ℚ), P*A = B ∧ P*U = U * Matrix.diagonal d ∧
      (P*P).trace = ∑ j, d j ^ 2 := by
  obtain ⟨H,t⟩ := square_right_inverse h
  have u : U * (Matrix.diagonal a * V * H) = 1 := by
    rw [← mul_assoc,← mul_assoc,← x,t]
  let R := Matrix.diagonal a * V * H
  have r : R*U = 1 := Matrix.mul_eq_one_comm.mp u
  have g : Matrix.diagonal a * (V * H * U) = 1 := by
    rw [← mul_assoc,← mul_assoc]; exact r
  have nz (i : Fin n) : a i ≠ 0 := by
    have l := congrArg (fun M : SquareQ n => M i i) g
    simp only [Matrix.diagonal_mul,Matrix.one_apply_eq] at l
    exact left_ne_zero_of_mul (l.trans_ne one_ne_zero)
  let d := fun i => b i / a i
  let P := U * Matrix.diagonal d * R
  have k : P*U = U * Matrix.diagonal d := by
    unfold P
    rw [mul_assoc,r,mul_one]
  have p : Matrix.diagonal d * Matrix.diagonal a = Matrix.diagonal b := by
    rw [Matrix.diagonal_mul_diagonal]
    exact congrArg _ (funext fun i => div_mul_cancel₀ _ (nz i))
  refine ⟨P,d,?_,k,?_⟩
  · rw [x,y,← mul_assoc,← mul_assoc,k,mul_assoc U _ (Matrix.diagonal a),p]
  · have eq : P*P = U * (Matrix.diagonal d * Matrix.diagonal d) * R := by
      calc
        _ = P * (U * Matrix.diagonal d * R) := rfl
        _ = _ := by rw [← mul_assoc P _ R,← mul_assoc P U,k,mul_assoc U _ (Matrix.diagonal d)]
    rw [eq,Matrix.trace_mul_cycle,r,one_mul,Matrix.diagonal_mul_diagonal,Matrix.trace_diagonal]
    simp [sq]

end
end GraphCounts.BitLayer.OnePass.Cut
