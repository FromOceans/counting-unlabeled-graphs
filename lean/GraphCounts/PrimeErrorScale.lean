import GraphCounts.PrimeLargeError

/-! The leading correction on the double logarithm of the allowed
pointwise factor is half the correction obtained by squaring m. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset Decode
open scoped Classical
noncomputable section


theorem error_parameters {D : ℕ} (h : 32 ≤ D.size) :
    ∃ k B a r, 8 ≤ B ∧ 0 < k ∧ 5*2^r ≤ 2^a ∧
      gridLoss k B + a ≤ gridBits k B ∧ 1+a+gridBits k B ≤ D ∧
      D ≤ 2*r + (D*gridScale D).sqrt + 41*gridDim D ∧
      2*D ≤ 2*(residualBits k B+r) + (D*gridScale D).sqrt + 55*gridDim D := by
  let t := gridScale D
  let k := gridDim D
  let B := gridStart D k t
  let a := gridGain D k B
  obtain ⟨p,r⟩ := grid_threshold h
  change 32 ≤ t at p
  change t ≤ k at r
  obtain ⟨u,v⟩ := grid_dim_bounds (D := D) (k := k) (show 0 < t by omega) rfl
  obtain ⟨b,f,g,y⟩ := grid_round (by omega : 8 ≤ t) r u v
  change 8 ≤ B at b
  change 2*gridBits k B ≤ _ at f
  change D+k*t ≤ 2*gridBits k B + 4*k at g
  change 2*axisBits k B ≤ k*t+8*k at y
  have loss : gridLoss k B ≤ k*t+18*k := grid_loss_bound rfl (by omega) u y
  have big : k*t+40*k+6 ≤ D := by
    apply le_trans _ u
    have l := Nat.mul_le_mul_left t (show 32 ≤ k by omega)
    nlinarith only [Nat.mul_le_mul_left k l,Nat.mul_le_mul_left k p,p,r]
  have ok : 3 ≤ a ∧ gridLoss k B + a ≤ gridBits k B ∧ 1+a+gridBits k B ≤ D ∧
      D ≤ 2*a+k*t+40*k ∧ D ≤ a+gridBits k B+22*k := by unfold a gridGain; omega
  have c : k*t ≤ (D*t).sqrt := by
    apply Nat.le_sqrt'.mpr
    nlinarith only [Nat.mul_le_mul_right t u]
  refine ⟨k,B,a,a-3,b,by omega,?_,ok.2.1,ok.2.2.1,?_,?_⟩
  · have z : 2^a = 8*2^(a-3) := by
      conv_lhs => rw [show a=3+(a-3) by omega,pow_add]
      rfl
    omega
  · change D ≤ 2*(a-3)+(D*t).sqrt+41*k
    omega
  · change 2*D ≤ 2*(residualBits k B+(a-3))+(D*t).sqrt+55*k
    unfold residualBits
    omega

theorem large_error_sharp {D n : ℕ} (h : 32 ≤ D.size) (v : 2^D ≤ n) :
    ∃ r b, D ≤ 2*r + (D*gridScale D).sqrt + 41*gridDim D ∧
      2*D ≤ 2*b + (D*gridScale D).sqrt + 55*gridDim D ∧
      ∀ {w : ℕ} (t : Contraction w) (out : Wire w →ₗ[ℚ] ℚ),
        (leaves t).Nodup → (∀ x, 0 < x → x ≤ n → x ∈ leaves t) →
        ApproxPartitions (2^b) n t out → 2^(2^r) ≤ (n+1)*w := by
  obtain ⟨k,B,a,r,l,c,s,u,p,y,z⟩ := error_parameters h
  refine ⟨r,residualBits k B+r,y,z,?_⟩
  intro w t out nd all rep
  exact large_error_grid l c s u ((Nat.pow_le_pow_right (by decide) p).trans v) all nd rep

end
end GraphCounts.BitLayer.OnePass.Cut
