import GraphCounts.PrimeRoundTotal

/-! A pointwise approximation on any admissible hierarchy,
independent of the larger lengths that are kept as scalar leaves. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset Decode
open scoped Classical
noncomputable section

variable {x : ℕ → ℕ} {I : List ℕ} {n u : ℕ} {t : SplitTree}

def estimatedTerm (n u : ℕ) (x : ℕ → ℕ) (t : SplitTree) (I : List ℕ) :=
  (n.factorial : ℚ) * 2^estimateTotal n u x t I / z (attach x (expandAt x t) I)

theorem estimate_near (v : 0 < u) (h : Admissible (2*u) t)
    (l : (labels t).length ≤ 2*u) (b : ∀ i ∈ I, 2*u < i)
    (s : (attach x (expandAt x t) I).sum = n) :
    Near (n^2/u) (tensor n (attach x (expandAt x t) I) []) (estimatedTerm n u x t I) := by
  let L := attach x (expandAt x t) I
  let Y := estimateTotal n u x t I
  have y : L.sum = n := s
  obtain ⟨a,c⟩ := total_error h l b s
  change Y ≤ energy L at a
  change 8*u*energy L ≤ 8*u*Y + 3*n^2 at c
  have d : energy L ≤ n^2/u+Y := by
    have j : energy L - Y ≤ n^2/u := by
      apply (Nat.le_div_iff_mul_le v).mpr
      nlinarith only [c,congrArg (u*·) (Nat.sub_add_cancel a),Nat.zero_le (n^2)]
    omega
  have p : Near (n^2/u) (2^energy L) (2^Y) := by
    constructor
    · rw [← pow_add]
      exact pow_le_pow_right₀ (by norm_num) d
    · rw [abs_of_pos (by positivity),← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
  have z' := near_scale p (show 0 ≤ (n.factorial:ℚ) / z L by positivity)
  change Near _ (tensor n L []) ((n.factorial:ℚ)*2^Y / z L)
  simp only [tensor,List.append_nil,y,if_true]
  rwa [div_mul_eq_mul_div,div_mul_eq_mul_div] at z'

end
end GraphCounts.BitLayer.OnePass.Cut
