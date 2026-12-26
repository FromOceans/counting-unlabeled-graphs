import GraphCounts.PrimeSlice

/-! A rank budget for disjoint rectangular blocks, and a padded
factorization through any dimension at least the rank. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset Decode
open scoped Classical
noncomputable section


variable {I J K : Type} [Fintype J] [Fintype K]

def sector (A : Matrix (K × I) (K × J) ℚ) (k : K) : Matrix I J ℚ :=
  A.submatrix (Prod.mk k) (Prod.mk k)

theorem sectors_rank (A : Matrix (K × I) (K × J) ℚ)
    (h : ∀ k l, k ≠ l → ∀ i j, A (k,i) (l,j) = 0) :
    ∑ k, (sector A k).rank ≤ A.rank := by
  let V := fun k => LinearMap.range (sector A k).mulVecLin
  have mem (x : ∀ k, ↥(V k)) : (fun t : K × I => (x t.1).val t.2) ∈
      LinearMap.range A.mulVecLin := by
    choose f e using fun k => (LinearMap.mem_range.mp (x k).property)
    refine LinearMap.mem_range.mpr ⟨fun b => f b.1 b.2,?_⟩
    funext ⟨k,i⟩
    change (∑ b : K × J, A (k,i) b * f b.1 b.2) = (x k).val i
    rw [Fintype.sum_prod_type,sum_eq_single k]
    · exact congrFun (e k) i
    · intro l _ ne
      exact sum_eq_zero (fun j _ => by rw [h k l ne.symm,zero_mul])
    · simp
  let F : (∀ k, ↥(V k)) →ₗ[ℚ] ↥(LinearMap.range A.mulVecLin) :=
    { toFun := fun x => ⟨_,mem x⟩
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have inj : Function.Injective F := by
    intro x y e
    funext k
    apply Subtype.ext
    funext i
    exact congrFun (congrArg Subtype.val e) (k,i)
  have b := LinearMap.finrank_le_finrank_of_injective inj
  rw [Module.finrank_pi_fintype] at b
  exact b

theorem sector_small {q w : ℕ} (v : 0 < q)
    (A : Matrix (Fin q × I) (Fin q × J) ℚ) (a : A.rank ≤ w)
    (h : ∀ k l, k ≠ l → ∀ i j, A (k,i) (l,j) = 0) :
    ∃ k, (sector A k).rank ≤ w/q := by
  by_contra! f
  have b := (sectors_rank A h).trans a
  have z := sum_le_sum (s := univ) (fun k _ => Nat.succ_le_of_lt (f k))
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at z
  exact (not_le_of_gt (Nat.lt_mul_div_succ w v)) (z.trans b)

theorem rank_factors [Fintype I] {w : ℕ} (A : Matrix I J ℚ) (h : A.rank ≤ w) :
    ∃ U : I → Fin w → ℚ, ∃ V : J → Fin w → ℚ,
      ∀ i j, A i j = ∑ k, U i k * V j k := by
  let R := Submodule.span ℚ (Set.range A.col)
  have d : Module.finrank ℚ R ≤ w := (A.rank_eq_finrank_span_cols.symm.le).trans h
  let b := Module.finBasis ℚ R
  let c (j : J) : ↥R := ⟨A.col j,Submodule.subset_span ⟨j,rfl⟩⟩
  let E := Fin.castLE d
  let u (i : I) := Function.extend E (fun k => (b k).val i) (fun _ => (0:ℚ))
  let v (j : J) := Function.extend E (fun k => b.repr (c j) k) (fun _ => (0:ℚ))
  refine ⟨u,v,?_⟩
  intro i j
  have s := congrArg (fun x : ↥R => x.val i) (b.sum_repr (c j))
  simp only [Submodule.coe_sum,sum_apply,Submodule.coe_smul_of_tower,Pi.smul_apply,smul_eq_mul] at s
  apply s.symm.trans
  have inj : Function.Injective E := Fin.castLE_injective d
  apply Fintype.sum_of_injective E inj
  · intro k hk
    rw [show u i k = 0 from Function.extend_apply' _ _ _ hk,zero_mul]
  · intro k
    unfold u v
    rw [inj.extend_apply,inj.extend_apply,mul_comm]

end
end GraphCounts.BitLayer.OnePass.Cut
