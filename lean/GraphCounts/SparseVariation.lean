import GraphCounts.SparseExecutable

/-! Count each start of a horizontal run by a decrease of the lower
endpoint or an increase of the upper endpoint. Clip at the current height. -/
namespace GraphCounts.BitLayer.Sparse.Frame
open Finset
variable (F : Frame) (D : ℕ)

def edge (h i : ℕ) :=
  if i = 0 then min h (F.hi i) else
    (min h (F.lo (i-1)) - F.lo i) + (min h (F.hi i) - F.hi (i-1))

def variation (h : ℕ) := ∑ i ∈ range (D+1), F.edge h i

def leftEnds (u v : ℕ) := starts ((F.active D u v).image Fin.val)

variable {F D} {u v i : ℕ}

theorem edge_mono (F : Frame) (h : u ≤ v) (i : ℕ) : F.edge u i ≤ F.edge v i := by
  unfold edge
  split <;> omega

theorem edge_grows (z : F.Clean D u v) (e : i ∈ F.leftEnds D u v) :
    F.edge u i + (v-u) ≤ F.edge v i := by
  obtain ⟨h,n⟩ := mem_filter.mp e
  obtain ⟨j,hj,rfl⟩ := mem_image.mp h
  obtain ⟨a,b⟩ := (mem_filter.mp hj).2
  have l := z.1
  rw [edge,edge]
  by_cases t : j.val = 0
  · rw [if_pos t,if_pos t]; omega
  rw [if_neg t,if_neg t]
  have bound : j.val-1 ≤ D := by omega
  have alt : v ≤ F.lo (j.val-1) ∨ F.hi (j.val-1) ≤ u := by
    by_contra! r
    have w := z.2 _ bound
    apply n.resolve_left t
    exact mem_image.mpr ⟨⟨j.val-1,by omega⟩,mem_filter.mpr ⟨mem_univ _,by
      change F.lo (j.val-1) ≤ u ∧ v ≤ F.hi (j.val-1)
      omega⟩,rfl⟩
  rcases alt with c|c <;> omega

theorem variation_step (z : F.Clean D u v) :
    F.variation D u + (v-u)*runCount (F.active D u v) ≤ F.variation D v := by
  let A := F.leftEnds D u v
  have sub : A ⊆ range (D+1) := by
    intro i hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp (mem_filter.mp hi).1
    exact mem_range.mpr j.isLt
  have e : (v-u)*runCount (F.active D u v) =
      ∑ i ∈ range (D+1), if i ∈ A then v-u else 0 := by
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr sub,sum_const,smul_eq_mul,mul_comm]
    rfl
  rw [e,variation,variation,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  split
  · next h => exact edge_grows z h
  · exact edge_mono F z.1 i

end GraphCounts.BitLayer.Sparse.Frame
