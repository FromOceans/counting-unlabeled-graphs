import GraphCounts.PrimeMatchBudget

/-! At precision u the width still has the two leading corrections
of the exact problem at order u. The tree can have any order n ≥ u. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset Decode
open scoped Classical
noncomputable section


theorem match_gain {D a : ℕ} (h : 32 ≤ D.size)
    (l : D ≤ 2*a+(D*gridScale D).sqrt+40*gridDim D) :
    2*gridDim D+14 ≤ a := by
  let k := gridDim D
  let t := gridScale D
  obtain ⟨p,r⟩ := grid_threshold h
  change 32 ≤ t at p
  change t ≤ k at r
  obtain ⟨u,v⟩ := grid_dim_bounds (D := D) (k := k) (show 0 < t by omega) rfl
  have c : (D*t).sqrt < (k+1)*t := by
    apply Nat.sqrt_lt'.mpr
    nlinarith only [Nat.mul_lt_mul_of_pos_right v (show 0 < t by omega)]
  have big : k*t+46*k ≤ D := by
    apply le_trans _ u
    have b := Nat.mul_le_mul_left t (show 32 ≤ k by omega)
    nlinarith only [Nat.mul_le_mul_left k b,Nat.mul_le_mul_left k p]
  change D ≤ 2*a+(D*t).sqrt+40*k at l
  change 2*k+14 ≤ a
  rw [add_mul,one_mul] at c
  omega

theorem tree_precision_cuts {D u n : ℕ} (h : 32 ≤ D.size) (v : 2^D ≤ u) (z : u ≤ n) :
    ∃ j, D ≤ 2*j+(D*gridScale D).sqrt+43*gridDim D ∧ gridDim D ≤ j ∧
      ∀ {W w : ℕ} (t : Contraction W),
        (∀ x, 0 < x → x ≤ u → x ∈ leaves t) →
        CutBudget (n^2/u) n u w t → 2^(2^j) ≤ w := by
  obtain ⟨a,p,l⟩ := grid_plan_total D h
  have big := match_gain h l
  obtain ⟨f,g⟩ := grid_threshold h
  let k := gridDim D
  let j := a-k-14
  have c : k ≤ j := by unfold j k; omega
  have b : D ≤ 2^j := by
    apply (Nat.lt_size_self D).le.trans
    apply Nat.pow_le_pow_right (by decide)
    exact le_trans (show D.size ≤ gridScale D by unfold gridScale; omega) (g.trans c)
  refine ⟨j,by unfold j k; omega,c,?_⟩
  intro W w t all rep
  unfold gridPlan at p
  dsimp only at p
  split at p
  · next hplan =>
      obtain ⟨lo,r,loss,cap⟩ := hplan
      have y := Option.some.inj p
      rw [y] at loss cap
      let B := gridStart D k (gridScale D)
      change 1+a+gridBits k B ≤ D at cap
      have s : j+1+k+13 ≤ a := by unfold j k; omega
      have e := match_dyadic_cuts lo r s ((Nat.pow_le_pow_right (by decide) cap).trans v)
        z loss all rep
      have m : 8*2^(j+1)*2^gridBits k B+1 ≤ 2^(2^j) := by
        rw [show (8:ℕ) = 2^3 by decide,← pow_add,← pow_add]
        apply Nat.succ_le_of_lt
        exact Nat.pow_lt_pow_right (by decide) (by omega)
      have q := e.trans (Nat.mul_le_mul_left w m)
      rw [pow_succ,mul_two,pow_add] at q
      exact Nat.le_of_mul_le_mul_right q (by positivity)
  · contradiction

theorem tree_precision {D u n : ℕ} (h : 32 ≤ D.size) (v : 2^D ≤ u) (z : u ≤ n) :
    ∃ j, D ≤ 2*j+(D*gridScale D).sqrt+43*gridDim D ∧
      ∀ {w : ℕ} (t : Contraction w) (out : Wire w →ₗ[ℚ] ℚ),
        (leaves t).Nodup → (∀ x, 0 < x → x ≤ n → x ∈ leaves t) →
        ApproxPartitions (n^2/u) n t out → 2^(2^j) ≤ w := by
  obtain ⟨j,a,_,b⟩ := tree_precision_cuts h v z
  exact ⟨j,a,fun t out nd all rep => b t (fun i y r => all i y (r.trans z)) (slice_budget nd rep)⟩

theorem tree_exponential_error {D n : ℕ} (h : 32 ≤ D.size) (v : 2^D ≤ n) :
    ∃ j, D ≤ 2*j+(D*gridScale D).sqrt+43*gridDim D ∧
      ∀ {w : ℕ} (t : Contraction w) (out : Wire w →ₗ[ℚ] ℚ),
        (leaves t).Nodup → (∀ x, 0 < x → x ≤ n → x ∈ leaves t) →
        ApproxPartitions n n t out → 2^(2^j) ≤ w := by
  have p := (Nat.pow_pos (by decide : 0 < 2) (n := D)).trans_le v
  simpa only [sq,Nat.mul_div_cancel _ p] using tree_precision h v le_rfl

end
end GraphCounts.BitLayer.OnePass.Cut
