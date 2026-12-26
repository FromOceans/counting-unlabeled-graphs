import GraphCounts.PrimeWindowSharp
import GraphCounts.PrimeTreeSharp

/-! A single finite comparison between the best rank over orders,
the prime order, the actual cache and the number of calls. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset
noncomputable section

def menuRanks (n : ℕ) : Set ℕ :=
  {r | ∃ L, L.Perm (OnePass.order n) ∧ orderRank n L = r}

def leastRank (n : ℕ) := sInf (menuRanks n)

theorem rank_attained (n : ℕ) :
    ∃ L, L.Perm (OnePass.order n) ∧ orderRank n L = leastRank n :=
  Nat.sInf_mem (s := menuRanks n) ⟨_,OnePass.order n,List.Perm.refl _,rfl⟩

theorem least_plan {D a n : ℕ} (h : gridPlan D = some a) (v : 2^D ≤ n) :
    2^(2^a) ≤ leastRank n := by
  obtain ⟨L,e,r⟩ := rank_attained n
  rw [← r]
  have m := BulkDP.order_menu n
  apply grid_plan_ok h v
  · have b : 1 ∉ BulkDP.order n := fun h => by have := m.lower _ h; omega
    apply e.nodup_iff.mpr
    simp [OnePass.order,List.nodup_append,m.unique]
    exact fun _ hx f => b (f ▸ hx)
  · intro x l u
    apply e.mem_iff.mpr
    by_cases a : x = 1
    · simp [OnePass.order,a]
    exact List.mem_append.mpr (.inl (m.covers _ (by omega) (by omega)))

theorem rank_to_calls (n m : ℕ) :
    leastRank n ≤ orderRank n (OnePass.order n) ∧
    orderRank n (OnePass.order n) ≤ (evaluate n m).2.size ∧
    (evaluate n m).2.size ≤ calls n m := by
  refine ⟨Nat.sInf_le (s := menuRanks n) ⟨_,List.Perm.refl _,rfl⟩,?_,?_⟩
  · apply Finset.sup_le
    exact fun i _ => cut_rank_upper n m _ _ (List.take_append_drop i _).symm
  · rw [calls_eq,← Std.HashMap.length_keys,
      ← List.toFinset_card_of_nodup Std.HashMap.nodup_keys,card_eq_sum_ones]
    exact (sum_le_sum (fun _ _ => Nat.succ_pos _)).trans (Nat.le_add_left _ _)

theorem optimal_scale {D n : ℕ} (m : ℕ) (h : 64 ≤ D.size)
    (l : 2^D ≤ n) (u : n ≤ 2^(D+1)) :
    ∃ a b : ℕ, D ≤ 2*a + (D*gridScale D).sqrt + 40*gridDim D ∧
      2*b + (D*gridScale D).sqrt ≤ D + 90*gridDim D ∧
      2^(2^a) ≤ leastRank n ∧
      leastRank n ≤ orderRank n (OnePass.order n) ∧
      orderRank n (OnePass.order n) ≤ (evaluate n m).2.size ∧
      (evaluate n m).2.size ≤ calls n m ∧ calls n m ≤ 2^(2^b) := by
  obtain ⟨a,p,z⟩ := grid_plan_total D (by omega)
  obtain ⟨x,y,r⟩ := rank_to_calls n m
  exact ⟨a,doubleCap D,z,double_cap_approx h,least_plan p l,x,y,r,
    (max_le_iff.mp (double_cap_bound m h u)).2⟩

theorem calls_vs_optimum {D n : ℕ} (m : ℕ) (h : 64 ≤ D.size)
    (l : 2^D ≤ n) (u : n ≤ 2^(D+1)) :
    calls n m ≤ (leastRank n)^(2^(65*gridDim D)) := by
  obtain ⟨a,b,x,y,z,_,_,_,r⟩ := optimal_scale m h l u
  apply r.trans
  apply le_trans _ (Nat.pow_le_pow_left z _)
  rw [← pow_mul,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) (by omega))

end
end GraphCounts.BitLayer.OnePass.Cut
