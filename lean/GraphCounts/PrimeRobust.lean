import GraphCounts.PrimeNearTree

/-! A single exponent chosen from the input length gives both the
allowed distortion and the width obstruction, for all trees. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset Decode
open scoped Classical
noncomputable section

variable {e E R w n : ℕ} {t : Contraction w} {out : Wire w →ₗ[ℚ] ℚ}

theorem flex_tree_grid {k W m : ℕ} {I : Axes k}
    (goal : Tradeoff m e E R) (g : PrimeBox I W) (a : 2 ≤ (vertices I).card)
    (l : 2*m*W ≤ n) (z : 9*m*axisSum I < (vertices I).card)
    (h : ∀ x ∈ vertices I, labelProd x ∈ leaves t) (one : 1 ∈ leaves t)
    (big : WideResidual I m e) (nd : (leaves t).Nodup) (rep : ApproxPartitions E n t out) :
    2^R ≤ (n+1)*w := by
  have full : sideGrid I (leaves t) = vertices I := filter_true_of_mem h
  obtain ⟨s,c,b,d⟩ := grid_subtree (t := t) g a (by rw [full]; omega)
  have cover (i) (hi : i ∈ leaves t) : i ∈ leaves s ++ outside s t := by
    by_cases e : i ∈ leaves s
    · exact List.mem_append.mpr (.inl e)
    · exact List.mem_append.mpr (.inr ((outside_iff i).mpr ⟨hi,e⟩))
  have sep : (leaves s).Disjoint (outside s t) :=
    fun i x y => ((outside_iff i).mp y).2 x
  have q : sideGrid I (leaves s ++ outside s t) = vertices I :=
    filter_true_of_mem fun x hx => cover _ (h x hx)
  have f := grid_union_bound I (leaves s) (outside s t)
  rw [q] at f
  exact flex_grid g goal sep (cover 1 one) (fun x hx => cover _ (h x hx)) b
    (by omega) l z big (near_subtree c nd rep)

theorem adaptive_dyadic {n k B a : ℕ}
    (goal : Tradeoff (2^a) e E R)
    (big : WideResidual (dyadicAxes k B) (2^a) e) (l : 8 ≤ B) (c : 0 < k)
    (u : gridLoss k B + a ≤ gridBits k B) (v : 2^(1+a+gridBits k B) ≤ n)
    (all : ∀ x, 0 < x → x ≤ n → x ∈ leaves t)
    (nd : (leaves t).Nodup) (rep : ApproxPartitions E n t out) :
    2^R ≤ (n+1)*w := by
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
  apply flex_tree_grid goal g (by omega) _ h _
    (all 1 Nat.one_pos ((Nat.pow_pos (by decide : 0 < 2)).trans_le cap)) big nd rep
  · simpa only [pow_add,pow_one] using v
  · intro y hy
    apply all _ _ ((g.cap _ hy).trans cap)
    unfold labelProd
    exact prod_pos fun j _ => (g.prime j _ (Fintype.mem_piFinset.mp hy j)).pos

theorem flex_dyadic {n k B a : ℕ}
    (goal : Tradeoff (2^a) (2^a) E R) (l : 8 ≤ B) (c : 0 < k)
    (u : gridLoss k B + a ≤ gridBits k B) (v : 2^(1+a+gridBits k B) ≤ n)
    (all : ∀ x, 0 < x → x ≤ n → x ∈ leaves t)
    (nd : (leaves t).Nodup) (rep : ApproxPartitions E n t out) :
    2^R ≤ (n+1)*w := by
  exact adaptive_dyadic goal (dyadic_separation (dyadic_enough l u)) l c u v all nd rep

theorem flex_plan {n D a : ℕ}
    (goal : Tradeoff (2^a) (2^a) E R) (h : gridPlan D = some a) (v : 2^D ≤ n)
    (all : ∀ x, 0 < x → x ≤ n → x ∈ leaves t)
    (nd : (leaves t).Nodup) (rep : ApproxPartitions E n t out) :
    2^R ≤ (n+1)*w := by
  unfold gridPlan at h
  dsimp only at h
  split at h
  · next u =>
      obtain ⟨b,c,s,l⟩ := u
      have e := Option.some.inj h
      rw [e] at s l
      exact flex_dyadic goal b c s ((Nat.pow_le_pow_right (by decide) l).trans v) all nd rep
  · contradiction

theorem near_tree_grid {k W m : ℕ} {I : Axes k} (g : PrimeBox I W) (a : 2 ≤ (vertices I).card)
    (l : 2*m*W ≤ n) (z : 9*m*axisSum I < (vertices I).card)
    (h : ∀ x ∈ vertices I, labelProd x ∈ leaves t) (one : 1 ∈ leaves t)
    (big : WideResidual I m m) (nd : (leaves t).Nodup) (rep : ApproxPartitions m n t out) :
    2^m ≤ (n+1)*w := by
  exact flex_tree_grid (Or.inl ⟨rfl,rfl⟩) g a l z h one big nd rep

theorem near_dyadic {n k B a : ℕ} (l : 8 ≤ B) (c : 0 < k)
    (u : gridLoss k B + a ≤ gridBits k B) (v : 2^(1+a+gridBits k B) ≤ n)
    (all : ∀ x, 0 < x → x ≤ n → x ∈ leaves t)
    (nd : (leaves t).Nodup) (rep : ApproxPartitions (2^a) n t out) :
    2^(2^a) ≤ (n+1)*w := by
  exact flex_dyadic (Or.inl ⟨rfl,rfl⟩) l c u v all nd rep

theorem near_plan {n D a : ℕ} (h : gridPlan D = some a) (v : 2^D ≤ n)
    (all : ∀ x, 0 < x → x ≤ n → x ∈ leaves t)
    (nd : (leaves t).Nodup) (rep : ApproxPartitions (2^a) n t out) :
    2^(2^a) ≤ (n+1)*w := by
  exact flex_plan (Or.inl ⟨rfl,rfl⟩) h v all nd rep

theorem robust_sharp {D n : ℕ} (h : 32 ≤ D.size) (v : 2^D ≤ n) :
    ∃ a, D ≤ 2*a + (D*gridScale D).sqrt + 40*gridDim D ∧
      ∀ {w : ℕ} (t : Contraction w) (out : Wire w →ₗ[ℚ] ℚ),
        (leaves t).Nodup → (∀ x, 0 < x → x ≤ n → x ∈ leaves t) →
        ApproxPartitions (2^a) n t out → 2^(2^a) ≤ (n+1)*w := by
  obtain ⟨a,p,r⟩ := grid_plan_total D h
  exact ⟨a,r,fun {_} _ _ nd all rep => near_plan p v all nd rep⟩

theorem coded_sharp {D n : ℕ} (h : 32 ≤ D.size) (v : 2^D ≤ n) :
    ∃ a, D ≤ 2*a + (D*gridScale D).sqrt + 40*gridDim D ∧
      ∀ r, 5*r ≤ 2^a →
      ∀ {w : ℕ} (t : Contraction w) (out : Wire w →ₗ[ℚ] ℚ),
        (leaves t).Nodup → (∀ x, 0 < x → x ≤ n → x ∈ leaves t) →
        ApproxPartitions (2^a*r) n t out → 2^r ≤ (n+1)*w := by
  obtain ⟨a,p,u⟩ := grid_plan_total D h
  refine ⟨a,u,?_⟩
  intro r b w t out nd all rep
  exact flex_plan (Or.inr ⟨rfl,b⟩) p v all nd rep

end
end GraphCounts.BitLayer.OnePass.Cut
