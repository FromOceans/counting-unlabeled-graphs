import GraphCounts.PrimeTagTree

/-! Normalize by n before taking two logarithms. The bounds are
uniform even when n grows arbitrarily fast compared to u. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset Decode
open scoped Classical
noncomputable section


variable {D n u : ℕ}

def leastMasked (n u : ℕ) := sInf {w | RealizesMask n u w}

theorem mask_comparison (v : 0 < u) (z : u ≤ n) :
    RealizesMask n u (leastMasked n u) ∧
      leastWire n u ≤ leastMasked n u ∧ leastMasked n u ≤ (n+1)*leastWire n u := by
  have b := tag_realizes (least_wire_attained v z)
  have a := Nat.sInf_mem (s := {w | RealizesMask n u w}) ⟨_,b⟩
  refine ⟨a,Nat.sInf_le (s := {w | Realizes n u w}) ?_,Nat.sInf_le (s := {w | RealizesMask n u w}) b⟩
  obtain ⟨T,f,d,y,k⟩ := a
  exact ⟨T,f,d,y,fun L h _ => k L h⟩

theorem offset_dim (h : 64 ≤ D.size) : gridDim (D+2) ≤ gridDim D + 1 := by
  let k := gridDim D
  let s := gridScale D
  have y : 64 ≤ s := h.trans (Nat.le_add_right _ _)
  have a := size_mono_wire (Nat.le_add_right D 2)
  have t : s ≤ gridScale (D+2) := Nat.add_le_add a (size_mono_wire a)
  have r := (grid_dim_bounds (D := D) (k := k) (show 0 < s by omega) rfl).2
  have z := (grid_dim_bounds (D := D+2) (k := gridDim (D+2))
    (show 0 < gridScale (D+2) by omega) rfl).1
  by_contra! b
  have e : (k+2)^2*s ≤ D+2 := (Nat.mul_le_mul (Nat.pow_le_pow_left b 2) t).trans z
  nlinarith only [e,r,y,Nat.zero_le (k*s)]

theorem masked_scale (h : 64 ≤ D.size) (v : 2^(D+2) ≤ u) (b : u ≤ 2^(D+3)) (z : u ≤ n) :
    ∃ j k : ℕ, D ≤ 2*j+(D*gridScale D).sqrt+44*gridDim D ∧
      2*k+(D*gridScale D).sqrt ≤ D+102*gridDim D ∧
      RealizesMask n u (leastMasked n u) ∧
      n*2^(2^j) ≤ leastMasked n u ∧ leastMasked n u ≤ n*2^(2^k) := by
  have a := size_mono_wire (Nat.le_add_right D 2)
  have d : gridScale D ≤ gridScale (D+2) := Nat.add_le_add a (size_mono_wire a)
  have f := Nat.sqrt_le_sqrt (Nat.mul_le_mul (Nat.le_add_right D 2) d)
  have c := offset_dim h
  have p : 0 < u := lt_of_lt_of_le (by positivity) v
  obtain ⟨j,l,r⟩ := masked_precision (by omega : 32 ≤ D.size) v z
  obtain ⟨_,k,_,x,_,_,y⟩ := wire_scale (h.trans a) v b z
  obtain ⟨t,_,o⟩ := mask_comparison p z
  have m : 64 ≤ gridDim D :=
    (h.trans (Nat.le_add_right _ _)).trans (grid_threshold (by omega)).2
  refine ⟨j,k+1,l,by omega,t,?_,?_⟩
  · obtain ⟨T,g,nd,q,u⟩ := t
    exact r T g nd (fun i i0 i1 => (q i).mpr ⟨i0,i1⟩) u
  · apply o.trans
    apply (Nat.mul_le_mul (show n+1 ≤ n*2 by omega) y).trans
    rw [mul_assoc,← pow_succ',pow_succ 2 k]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
      (by
        have : 0 < 2^k := by positivity
        omega))

end
end GraphCounts.BitLayer.OnePass.Cut
