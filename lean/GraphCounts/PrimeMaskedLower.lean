import GraphCounts.PrimeMaskedCut

/-! Keep half of the total weight for translating. The original
factor 2^(floor(n^2/u)) fits at one quarter of the old precision. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset Decode
open scoped Classical
noncomputable section


variable {n u D v j : ℕ}

theorem halved_precision (p : 0 < v) (a : 4*v ≤ u) :
    n^2/u ≤ (n-n/2)^2/v := by
  apply (Nat.le_div_iff_mul_le p).mpr
  have k := (Nat.mul_le_mul_right (n^2/u) a).trans (Nat.mul_div_le _ _)
  have t := Nat.pow_le_pow_left (show n ≤ 2*(n-n/2) by omega) 2
  nlinarith only [k,t]

theorem translate_count (p : 0 < v) (n : ℕ) :
    ∃ q, 0 < q ∧ (n-n/2)+(q-1)*v ≤ n ∧ n ≤ 2*v*q := by
  refine ⟨n/2/v+1,Nat.succ_pos _,?_,?_⟩
  · rw [Nat.add_sub_cancel,mul_comm]
    have := Nat.mul_div_le (n/2) v
    omega
  · rw [mul_assoc]
    have := Nat.lt_mul_div_succ (n/2) p
    omega

theorem width_reserve (h : 32 ≤ D.size) (b : gridDim D ≤ j) :
    2*2^D * 2^(2^(j-1)) ≤ 2^(2^j) := by
  have f : 2 ≤ D.size.size := by
    apply Nat.lt_size.mpr
    omega
  have z : D.size+2 ≤ j := by
    have := (grid_threshold h).2.trans b
    unfold gridScale at this
    omega
  have k : D+1 ≤ 2^(j-1) :=
    (Nat.lt_size_self D).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  rw [← pow_succ',← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have e : 2^j = 2^(j-1)*2 := by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
  omega

theorem masked_precision (h : 32 ≤ D.size) (v : 2^(D+2) ≤ u) (z : u ≤ n) :
    ∃ j, D ≤ 2*j+(D*gridScale D).sqrt+44*gridDim D ∧
      ∀ {w : ℕ} (t : Contraction w) (out : Wire w →ₗ[ℚ] ℚ),
        (leaves t).Nodup → (∀ x, 0 < x → x ≤ n → x ∈ leaves t) →
        Masked (n^2/u) n t out → n*2^(2^j) ≤ w := by
  have a : 4*2^D ≤ u := by rw [pow_add,mul_comm] at v; exact v
  have p : 0 < 2^D := by positivity
  obtain ⟨j,k,b,y⟩ := tree_precision_cuts h le_rfl (show 2^D ≤ n-n/2 by omega)
  have big := (grid_threshold h).1.trans (grid_threshold h).2
  refine ⟨j-1,by omega,?_⟩
  intro w t out nd all rep
  obtain ⟨q,r,l,m⟩ := translate_count p n
  have c := masked_budget nd (all 1 Nat.one_pos (by omega)) rep
    (halved_precision p a) r l
  have s := y t (fun i hi hi' => all i hi (by omega)) c
  apply le_trans _ ((Nat.le_div_iff_mul_le r).mp s)
  apply (Nat.mul_le_mul_right _ m).trans
  rw [mul_right_comm]
  exact Nat.mul_le_mul_right _ (width_reserve h b)

end
end GraphCounts.BitLayer.OnePass.Cut
