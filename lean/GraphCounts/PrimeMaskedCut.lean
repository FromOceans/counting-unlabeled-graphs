import GraphCounts.PrimeMatchSharp
import GraphCounts.PrimeShiftSlice

/-! Requiring the support to be exact turns the translation principle
into a smaller rank budget for every cut used by the grid proof. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset Decode
open scoped Classical
noncomputable section


variable {w e E m n q u : ℕ} {s t : Contraction w} {out : Wire w →ₗ[ℚ] ℚ}

def Masked (e n : ℕ) (t : Contraction w) (out : Wire w →ₗ[ℚ] ℚ) :=
  ∀ L : List ℕ, Supported (leaves t) L →
    Near e (tensor n L []) (out (contract t L.count))

theorem near_weaken {x y : ℚ} (a : Near e x y) (h : e ≤ E) : Near E x y := by
  have v : 0 ≤ x := nonneg_of_mul_nonneg_right ((abs_nonneg y).trans a.2) (by positivity)
  have b : 0 ≤ y := nonneg_of_mul_nonneg_right (v.trans a.1) (by positivity)
  have p : (2:ℚ)^e ≤ 2^E := pow_le_pow_right₀ (by norm_num) h
  exact ⟨a.1.trans (mul_le_mul_of_nonneg_right p b),a.2.trans (mul_le_mul_of_nonneg_right p v)⟩

theorem masked_cut (a : Subtree s t) (nd : (leaves t).Nodup)
    (rep : Masked e n t out) (h : e ≤ E) :
    SmallCut E n (leaves s) (outside s t) w := by
  obtain ⟨A,B,f⟩ := subtree_factor n a nd out
  refine ⟨A*B,by simpa using (Matrix.rank_mul_le_left A B).trans A.rank_le_card_width,?_⟩
  intro R T
  rw [← f]
  let X := R.val.toList ++ T.val.toList
  have eq : flat n (leaves s) (outside s t) R T = tensor n X [] := by simp [flat,tensor,X]
  rw [eq]
  exact near_weaken (rep X (combined_support a R T)) h

theorem masked_budget (nd : (leaves t).Nodup) (one : 1 ∈ leaves t)
    (rep : Masked e n t out) (h : e ≤ E) (v : 0 < q)
    (z : m+(q-1)*u ≤ n) : CutBudget E m u (w/q) t := by
  intro s a left right
  have d : (leaves s).Disjoint (outside s t) := fun i l r => ((outside_iff i).mp r).2 l
  have x := masked_cut a nd rep h
  by_cases b : 1 ∈ leaves s
  · obtain ⟨i,y,p,c⟩ := right
    exact slice_swap (shift_ones (small_swap x) d.symm y b p v
      ((Nat.add_le_add_left (Nat.mul_le_mul_left _ c) m).trans z))
  · obtain ⟨i,y,p,c⟩ := left
    exact shift_ones x d y ((outside_iff 1).mpr ⟨one,b⟩) p v
      ((Nat.add_le_add_left (Nat.mul_le_mul_left _ c) m).trans z)

end
end GraphCounts.BitLayer.OnePass.Cut
