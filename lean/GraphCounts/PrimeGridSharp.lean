import GraphCounts.PrimeGridError

/-! The leading correction and its log-log component are both
visible in the finite lower bound for all orders. -/
namespace GraphCounts.BitLayer.OnePass.Cut

theorem grid_plan_total (D : ℕ) (h : 32 ≤ D.size) :
    ∃ a, gridPlan D = some a ∧
      D ≤ 2*a + (D*gridScale D).sqrt + 40*gridDim D := by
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
  have loss : gridLoss k B ≤ k*t+18*k := grid_loss_bound rfl (by omega) u y
  have big : k*t+40*k ≤ D := by
    apply le_trans _ u
    have l := Nat.mul_le_mul_left t (show 32 ≤ k by omega)
    nlinarith only [Nat.mul_le_mul_left k l,Nat.mul_le_mul_left k p]
  have ok : gridLoss k B + a ≤ gridBits k B ∧ 1+a+gridBits k B ≤ D ∧
      D ≤ 2*a+k*t+40*k := by unfold a gridGain; omega
  have c : k*t ≤ (D*t).sqrt := by
    apply Nat.le_sqrt'.mpr
    nlinarith only [Nat.mul_le_mul_right t u]
  refine ⟨a,?_,?_⟩
  · have check : 8 ≤ B ∧ 0 < k ∧ gridLoss k B + a ≤ gridBits k B ∧
        1+a+gridBits k B ≤ D := ⟨b,by omega,ok.1,ok.2.1⟩
    unfold gridPlan
    dsimp only
    exact if_pos check
  · change D ≤ 2*a+(D*t).sqrt+40*k
    omega

theorem all_orders_sharp {D n : ℕ} (h : 32 ≤ D.size) (v : 2^D ≤ n)
    {L : List ℕ} (nd : L.Nodup) (all : ∀ x, 0 < x → x ≤ n → x ∈ L) :
    ∃ a, D ≤ 2*a + (D*gridScale D).sqrt + 40*gridDim D ∧
      2^(2^a) ≤ orderRank n L := by
  obtain ⟨a,p,r⟩ := grid_plan_total D h
  exact ⟨a,r,grid_plan_ok p v nd all⟩

theorem all_orders_bits {D n : ℕ} (h : 32 ≤ D.size) (v : 2^D ≤ n)
    {L : List ℕ} (nd : L.Nodup) (all : ∀ x, 0 < x → x ≤ n → x ∈ L) :
    D ≤ 2*(orderRank n L).size.size + (D*gridScale D).sqrt + 40*gridDim D := by
  obtain ⟨a,r,w⟩ := all_orders_sharp h v nd all
  have b := Nat.lt_size.mpr (Nat.lt_size.mpr w).le
  omega

end GraphCounts.BitLayer.OnePass.Cut
