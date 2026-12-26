import GraphCounts.PrimeWireScalar

/-! A finite upper bound for the same model and precision used by
tree_precision. The parameter n affects the tables but not the width. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset Decode
open scoped Classical
noncomputable section


variable {n u S : ℕ} {t : SplitTree} {I : List ℕ}

def Realizes (n u w : ℕ) := ∃ T : Contraction w, ∃ out : Wire w →ₗ[ℚ] ℚ,
    (leaves T).Nodup ∧ (∀ i, i ∈ leaves T ↔ 0 < i ∧ i ≤ n) ∧
    ApproxPartitions (n^2/u) n T out

theorem retained_sum (a : Plan n S t I) {L : List ℕ} (h : ∀ i ∈ L, 0 < i) (b : L.sum = n) :
    (expandAt L.count t).sum ≤ n := by
  have e := (a.perm h b).sum_eq.trans b
  apply le_trans _ e.le
  clear e a
  induction I with
  | nil => exact le_rfl
  | cons i I ih => rw [attach,List.sum_append]; exact ih.trans (Nat.le_add_left _ _)

theorem realize_plan (v : 0 < u) (a : Plan n (2*u) t I) :
    Realizes n u (packetCap (2*u) (32*levels t*u) (heightCap (2*u))) := by
  have k := levels_pos t
  have m : 0 < 32*levels t*u := by positivity
  have f := packet_pos (2*u) (32*levels t*u) (heightCap (2*u))
  obtain ⟨T,_,cover,run⟩ := compile_tree (D := []) (H := heightCap (2*u)) n
    (by omega : 0 < 2*u) m a.adm (List.nodup_append.mp a.unique).2.1 (by simp)
    (by simpa using a.depth.trans (Nat.le_succ _))
  have y : leaves (prepend f T I) = I ++ labels t := by rw [prepend_leaves,cover]
  refine ⟨prepend f T I,readWire _ n.factorial,y.symm ▸ a.unique,?_,?_⟩
  · rw [y]; exact a.cover
  · intro L h b
    have pos := fun i hi => (h i hi).1
    obtain ⟨j,_,signal_eq⟩ := run L.count (root_mass a.short (retained_sum a pos b))
    rw [prepend_read f T n u signal_eq a.unique]
    exact a.near v pos b

theorem tree_upper (v : 0 < u) (a : u ≤ n) :
    ∃ h, 0 < h ∧ h ≤ heightCap (2*u) ∧
      Realizes n u (packetCap (2*u) (32*h*u) (heightCap (2*u))) := by
  obtain ⟨r,J,b⟩ := plan_exists (v.trans_le a) (show 0 < 2*u by omega)
  exact ⟨levels r,levels_pos r,b.depth,realize_plan v b⟩

end
end GraphCounts.BitLayer.OnePass.Cut
