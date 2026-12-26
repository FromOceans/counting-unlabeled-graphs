import GraphCounts.PrimeKernel

/-! The highest active feature isolates a nonzero coefficient.
This proves rational nonsingularity without convergence arguments. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset

variable {d : ℕ} {α : Type} {S : Finset α} {q : Fin d → ℚ} {x : α → Point d}

theorem kernel_strict (g : ∀ i, 1 < q i) (r : ℕ) (h : ∀ i ∈ S, ∀ j, x i j ≤ r)
    (e : Set.InjOn x S) (c : α → ℚ) (v : ∃ i ∈ S, c i ≠ 0) :
    0 < ∑ j ∈ S, c j * ∑ i ∈ S, c i * kernel q (x i) (x j) := by
  classical
  let A := S.filter (fun i => c i ≠ 0)
  have w : A.Nonempty := by
    obtain ⟨i,a,b⟩ := v
    exact ⟨i,mem_filter.mpr ⟨a,b⟩⟩
  obtain ⟨k,hk,t⟩ := exists_max_image A (fun i => ∑ j, x i j) w
  obtain ⟨u,z⟩ := mem_filter.mp hk
  have y : x k ∈ grid d r := Fintype.mem_piFinset.mpr
    (fun j => mem_range.mpr (Nat.lt_succ_of_le (h k u j)))
  have f : (∑ i ∈ S, c i * feat q (x k) (x i)) = c k * feat q (x k) (x k) := by
    apply sum_eq_single_of_mem k u
    intro i hi ne
    by_cases a : c i = 0
    · rw [a,zero_mul]
    by_cases b : feat q (x k) (x i) = 0
    · rw [b,mul_zero]
    have l := t i (mem_filter.mpr ⟨hi,a⟩)
    have p : ∀ j ∈ (univ : Finset (Fin d)), x k j ≤ x i j := fun j _ => feat_le b j
    have eq := (sum_eq_sum_iff_of_le p).mp (le_antisymm (sum_le_sum p) l)
    exact (ne (e hi u (funext fun j => (eq j (mem_univ _)).symm))).elim
  rw [square_sum g r h]
  apply sum_pos' (fun a _ => div_nonneg (sq_nonneg _) (feat_pos g a).le)
  refine ⟨x k,y,?_⟩
  rw [f]
  exact div_pos (sq_pos_of_ne_zero (mul_ne_zero z (feat_pos g _).ne')) (feat_pos g _)

theorem kernel_independent (g : ∀ i, 1 < q i) (r : ℕ) (h : ∀ i ∈ S, ∀ j, x i j ≤ r)
    (e : Set.InjOn x S) (c : α → ℚ)
    (z : ∀ j ∈ S, (∑ i ∈ S, c i * kernel q (x i) (x j)) = 0) :
    ∀ i ∈ S, c i = 0 := by
  intro k hk
  by_contra t
  have w := kernel_strict g r h e c ⟨k,hk,t⟩
  exact w.ne' (sum_eq_zero fun j hj => by rw [z j hj,mul_zero])

end GraphCounts.BitLayer.OnePass.Cut
