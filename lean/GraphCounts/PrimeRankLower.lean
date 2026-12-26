import GraphCounts.PrimeRank
import GraphCounts.OrderComplete

/-! The minor really occurs in a flattening of the prescribed order. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset
open scoped Classical

theorem cut_rank_lower (n : ℕ) {p : ℕ} (g : Nat.Prime p) (v : 5 ≤ p) :
    ∃ P J, OnePass.order n = P ++ J ∧ J ≠ [] ∧
      (smoothBags n p (p+1)).card ≤ (flat n P J).rank := by
  obtain ⟨P,J,e,u,l,a⟩ := threshold n g v
  let S := smoothBags n p (p+1)
  have rows (R : ↥S) : (witness p R.val : Histogram) ∈ available n P := by
    have h := witness_budget R.property
    apply available_iff.mpr
    rw [Multiset.sum_coe]
    refine ⟨by omega,?_⟩
    intro i hi
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (Multiset.mem_coe.mp hi)
    have z := ((smooth_info R.property).2 x hx).1
    exact ⟨Nat.mul_pos g.pos z,l x z ((List.le_sum_of_mem
      (show p*x ∈ witness p R.val from List.mem_map_of_mem hx)).trans (by omega))⟩
  have cols (T : ↥S) : (column n p T.val : Histogram) ∈ available n J := by
    have h := column_weight T.property
    apply available_iff.mpr
    rw [Multiset.sum_coe]
    refine ⟨by omega,?_⟩
    intro i hi
    have m := Multiset.mem_coe.mp hi
    obtain ⟨y,z⟩ := col_info T.property g i m
    exact ⟨y,a i y ((List.le_sum_of_mem m).trans (by omega)) z⟩
  let f := fun R : ↥S => (⟨_,rows R⟩ : ↥(available n P))
  let j := fun T : ↥S => (⟨_,cols T⟩ : ↥(available n J))
  have r : (flat n P J).submatrix f j = minor n p := by
    ext R T
    exact as_list n (witness p R.val) (column n p T.val)
  have z := rank_restrict (flat n P J) f j
  rw [r,minor_rank n g] at z
  exact ⟨P,J,e,u,z⟩

end GraphCounts.BitLayer.OnePass.Cut
