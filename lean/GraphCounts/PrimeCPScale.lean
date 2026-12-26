import GraphCounts.PrimeCPLower
import GraphCounts.PrimeProductScale

/-! Matching bounds in the same model. The upper bound uses
nonnegative rationals. The lower bound permits arbitrary signs. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset Decode
open scoped Classical
noncomputable section


theorem product_reindex (n q : ℕ) (p : 0 < n) :
    let s := (phiBall n (n/q)).card
    ∃ f : Fin s → ℕ → ℕ → ℚ, (∀ j i c, 0 ≤ f j i c) ∧
      ∀ L : List ℕ, productValue f n L = productTable n q (fun i => L.count i) := by
  let V := phiBall n (n/q)
  let E := (Fintype.equivFinOfCardEq (Fintype.card_coe V)).symm
  let g := fun z : Point n => fun i c =>
    (if i = 1 then productCoeff q z else 1) * productLeaf q z i c
  refine ⟨fun j => g (E j).val,?_,?_⟩
  · intro j i c
    dsimp only [g,productCoeff,productLeaf]
    split <;> positivity
  · intro L
    let u := fun z : ↥V => ∏ i ∈ Icc 1 n, g z.val i (L.count i)
    change (∑ j : Fin V.card, u (E j)) = _
    rw [Equiv.sum_comp E u,productTable]
    conv_rhs => rw [← sum_coe_sort]
    apply sum_congr rfl
    intro z _
    unfold u g
    rw [prod_mul_distrib,prod_ite_eq',if_pos (mem_Icc.mpr ⟨le_rfl,p⟩)]

theorem product_width :
    ∃ A B N : ℕ, 0 < A ∧ ∀ u n : ℕ, N ≤ u → u ≤ n →
      (∃ s ≤ 2^(B*u.sqrt), ∃ f : Fin s → ℕ → ℕ → ℚ,
        (∀ j i c, 0 ≤ f j i c) ∧ ProductApprox n (n^2/u) f) ∧
      (∀ {s : ℕ} (f : Fin s → ℕ → ℕ → ℚ), ProductApprox n (n^2/u) f → 2^(u.sqrt/A) ≤ s) := by
  obtain ⟨A,H,a,l⟩ := product_lower
  obtain ⟨B,K,b⟩ := product_scale
  refine ⟨A,B,max 1 (max H K),a,?_⟩
  intro u n h v
  obtain ⟨c,t⟩ := b u n (by omega) v
  obtain ⟨f,g,z⟩ := product_reindex n (n/u) (by omega)
  refine ⟨⟨_,c,f,g,?_⟩,l u n (by omega) v⟩
  intro L pos y
  rw [z]
  exact t L (fun i hi => ⟨pos i hi,(List.le_sum_of_mem hi).trans y.le⟩) y

end
end GraphCounts.BitLayer.OnePass.Cut
