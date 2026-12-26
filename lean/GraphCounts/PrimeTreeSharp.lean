import GraphCounts.PrimeTreeCut

/-! The lower bound holds for arbitrary binary contraction trees.
Shape, leaf order, tables and gates may all depend on n. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset
variable {w bound : ℕ} {t : Contraction w} {out : Wire w →ₗ[ℚ] ℚ}

theorem tree_dyadic {n k B a : ℕ} (l : 8 ≤ B) (c : 0 < k)
    (u : gridLoss k B + a ≤ gridBits k B) (v : 2^(1+a+gridBits k B) ≤ n)
    (all : ∀ x, 0 < x → x ≤ n → x ∈ leaves t)
    (lim : SubtreeLimit n t bound) :
    2^(2^a) ≤ bound := by
  have g := dyadic_box k B
  have h := dyadic_enough l u
  have cap : 2^gridBits k B ≤ n := (Nat.pow_le_pow_right (by decide : 0 < 2)
    (Nat.le_add_left (gridBits k B) (1+a))).trans v
  have posV : 0 < (vertices (dyadicAxes k B)).card := Nat.zero_lt_of_lt h
  obtain ⟨x,hx⟩ := card_pos.mp posV
  let i : Fin k := ⟨0,c⟩
  have p : 0 < axisSum (dyadicAxes k B) :=
    lt_of_lt_of_le (card_pos.mpr ⟨x i,Fintype.mem_piFinset.mp hx i⟩)
      (single_le_sum (f := fun j => (dyadicAxes k B j).card)
        (fun _ _ => Nat.zero_le _) (mem_univ i))
  have f : 0 < 9 * 2^a * axisSum (dyadicAxes k B) := by positivity
  apply tree_grid_bound g (by omega) _ h _
    (all 1 Nat.one_pos ((Nat.pow_pos (by decide : 0 < 2)).trans_le cap)) lim
  · simpa only [pow_add,pow_one] using v
  · intro y hy
    apply all _ _ ((g.cap _ hy).trans cap)
    unfold labelProd
    exact prod_pos fun j _ => (g.prime j _ (Fintype.mem_piFinset.mp hy j)).pos

theorem tree_plan_ok {n D a : ℕ} (h : gridPlan D = some a) (v : 2^D ≤ n)
    (all : ∀ x, 0 < x → x ≤ n → x ∈ leaves t)
    (lim : SubtreeLimit n t bound) :
    2^(2^a) ≤ bound := by
  unfold gridPlan at h
  dsimp only at h
  split at h
  · next u =>
      obtain ⟨b,c,s,l⟩ := u
      have e := Option.some.inj h
      rw [e] at s l
      exact tree_dyadic b c s ((Nat.pow_le_pow_right (by decide) l).trans v) all lim
  · contradiction

theorem subtree_sharp {D n : ℕ} (h : 32 ≤ D.size) (v : 2^D ≤ n)
    (all : ∀ x, 0 < x → x ≤ n → x ∈ leaves t)
    (lim : SubtreeLimit n t bound) :
    ∃ a, D ≤ 2*a + (D*gridScale D).sqrt + 40*gridDim D ∧ 2^(2^a) ≤ bound := by
  obtain ⟨a,p,r⟩ := grid_plan_total D h
  exact ⟨a,r,tree_plan_ok p v all lim⟩

theorem tree_sharp {D n : ℕ} (h : 32 ≤ D.size) (v : 2^D ≤ n)
    (nd : (leaves t).Nodup) (all : ∀ x, 0 < x → x ≤ n → x ∈ leaves t)
    (rep : Represents n t out) :
    ∃ a, D ≤ 2*a + (D*gridScale D).sqrt + 40*gridDim D ∧ 2^(2^a) ≤ w :=
  subtree_sharp h v all (fun _ c => tree_rank c nd rep)

theorem promised_sharp {D n : ℕ} (h : 32 ≤ D.size) (v : 2^D ≤ n)
    (nd : (leaves t).Nodup) (all : ∀ x, 0 < x → x ≤ n → x ∈ leaves t)
    (rep : OnPartitions n t out) :
    ∃ a, D ≤ 2*a + (D*gridScale D).sqrt + 40*gridDim D ∧ 2^(2^a) ≤ (n+1)*w :=
  subtree_sharp h v all (fun _ c => promised_rank c nd rep)

end GraphCounts.BitLayer.OnePass.Cut
