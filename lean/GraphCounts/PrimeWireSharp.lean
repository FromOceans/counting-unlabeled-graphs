import GraphCounts.PrimeWireBudget
import GraphCounts.PrimeMatchSharp

/-! Uniform upper and lower bounds for the least width at variable
precision, on valid partitions only. No dependence on n in either bound. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset Decode
open scoped Classical
noncomputable section


variable {D u n : ℕ}

theorem enlarged_dim (a : 64 ≤ D.size) : gridDim (enlarged D) ≤ gridDim D + 1 := by
  let k := gridDim D
  let s := gridScale D
  have h : D.size ≤ s := Nat.le_add_right _ _
  have y := (grid_threshold (D := D) (by omega)).2
  change s ≤ k at y
  have t : s ≤ gridScale (enlarged D) :=
    Nat.add_le_add (enlarged_size D) (size_mono_wire (enlarged_size D))
  have r := (grid_dim_bounds (D := D) (k := k) (show 0 < s by omega) rfl).2
  have z := (grid_dim_bounds (D := enlarged D) (k := gridDim (enlarged D))
    (show 0 < gridScale (enlarged D) by omega) rfl).1
  by_contra! b
  have e : (k+2)^2*s ≤ enlarged D :=
    (Nat.mul_le_mul (Nat.pow_le_pow_left b 2) t).trans z
  unfold enlarged at e
  nlinarith only [e,r,h,Nat.mul_le_mul_right s (show 2 ≤ k by omega)]

theorem wire_index_bound (a : 64 ≤ D.size) :
    2*wireIndex D + (D*gridScale D).sqrt ≤ D + 100*gridDim D := by
  have x := double_cap_approx (a.trans (enlarged_size D))
  have v : gridScale D ≤ gridScale (enlarged D) :=
    Nat.add_le_add (enlarged_size D) (size_mono_wire (enlarged_size D))
  have p := Nat.sqrt_le_sqrt (Nat.mul_le_mul (show D ≤ enlarged D from Nat.le_add_right _ _) v)
  have r := enlarged_dim a
  have k : D.size ≤ gridDim D :=
    (Nat.le_add_right _ _).trans (grid_threshold (by omega)).2
  unfold wireIndex
  have y : enlarged D = D+4*D.size := rfl
  omega

def leastWire (n u : ℕ) := sInf {w | Realizes n u w}

theorem least_wire_attained (v : 0 < u) (l : u ≤ n) : Realizes n u (leastWire n u) := by
  obtain ⟨h,_,_,r⟩ := tree_upper v l
  exact Nat.sInf_mem (s := {w | Realizes n u w}) ⟨_,r⟩

theorem wire_scale (h : 64 ≤ D.size) (l : 2^D ≤ u) (b : u ≤ 2^(D+1)) (z : u ≤ n) :
    ∃ j k : ℕ, D ≤ 2*j+(D*gridScale D).sqrt+43*gridDim D ∧
      2*k+(D*gridScale D).sqrt ≤ D+100*gridDim D ∧
      Realizes n u (leastWire n u) ∧
      2^(2^j) ≤ leastWire n u ∧ leastWire n u ≤ 2^(2^k) := by
  have v : 0 < u := lt_of_lt_of_le (by positivity) l
  obtain ⟨j,a,y⟩ := tree_precision (by omega : 32 ≤ D.size) l z
  obtain ⟨d,_,c,w⟩ := tree_upper v z
  have t := least_wire_attained v z
  refine ⟨j,wireIndex D,a,wire_index_bound h,t,?_,?_⟩
  · obtain ⟨T,out,o,q,r⟩ := t
    exact y T out o (fun i i0 i1 => (q i).mpr ⟨i0,i1⟩) r
  · exact (Nat.sInf_le (s := {w | Realizes n u w}) w).trans (packet_width h b c)

end
end GraphCounts.BitLayer.OnePass.Cut
