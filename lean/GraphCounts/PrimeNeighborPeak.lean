import GraphCounts.PrimeNeighborSum

/-! Every valid partition has a summand strictly larger than all
its weighted single-coordinate replacements. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset Decode
open scoped Classical
noncomputable section


variable {n s : ℕ} {f : Fin s → ℕ → ℕ → ℚ} {ε : ℚ} {D T : Finset ℕ} {L : List ℕ}

def neighborAt (L : List ℕ) (i y : ℕ) := exchange i L (List.replicate y i)

theorem neighbor_value (h : TestsWithin n ε f) (u : OnMenu n L) (x : L.sum = n)
    {i y : ℕ} (w : i ∈ Icc 1 n) (l : y ∈ alternatives n i L) :
    productValue f n (neighborAt L i y) ≤ ε := by
  have b : OnMenu n (List.replicate y i) := by
    intro k q
    rw [(List.mem_replicate.mp q).2]
    exact mem_Icc.mp w
  have t : L.count i ≠ (List.replicate y i).count i := by
    rw [List.count_replicate_self]
    exact (mem_erase.mp l).1.symm
  have e := h _ (exchange_menu u b i)
  rw [if_neg (Ne.symm (exchange_weight x (mem_Icc.mp w).1 t)),sub_zero] at e
  exact (le_abs_self _).trans e

def neighborCost (n : ℕ) (L : List ℕ) (f : Fin s → ℕ → ℕ → ℚ) (j : Fin s) : ℝ :=
  ∑ i ∈ Icc 1 n, ∑ y ∈ alternatives n i L, replWeight L i y *
    (localProd f (Icc 1 n) (neighborAt L i y) j : ℝ)

theorem neighbor_total (h : TestsWithin n ε f) (a : 0 ≤ ε) (u : OnMenu n L) (x : L.sum = n) :
    ∑ j, neighborCost n L f j ≤ 6*n*(ε:ℝ) := by
  unfold neighborCost
  rw [sum_comm]
  apply le_trans _ (mul_le_mul_of_nonneg_right (neighbor_sum u x) (by exact_mod_cast a))
  rw [sum_mul]
  apply sum_le_sum
  intro i w
  rw [sum_comm,sum_mul]
  apply sum_le_sum
  intro y l
  rw [← mul_sum,← Rat.cast_sum]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast neighbor_value h u x w l)
    (repl_pos _ _ _).le

theorem peak_at (h : TestsWithin n ε f) (a : 0 ≤ ε) (b : (6*(n:ℚ)+1)*ε < 1)
    (v : ∀ j i k, 0 ≤ f j i k) (u : OnMenu n L) (x : L.sum = n) :
    ∃ j, ∀ i ∈ Icc 1 n, ∀ y ∈ alternatives n i L,
      replWeight L i y * (localProd f (Icc 1 n) (neighborAt L i y) j : ℝ) <
        (localProd f (Icc 1 n) L j : ℝ) := by
  have e : 6*n*ε < productValue f n L := by
    have k := h L u
    rw [x,if_pos rfl,abs_le] at k
    linarith
  have t : ∑ j, neighborCost n L f j <
      ∑ j, (localProd f (Icc 1 n) L j : ℝ) := by
    rw [← Rat.cast_sum]
    apply (neighbor_total h a u x).trans_lt
    change 6*n*(ε:ℝ) < (productValue f n L : ℝ)
    exact_mod_cast e
  obtain ⟨j,g⟩ : ∃ j, neighborCost n L f j < (localProd f (Icc 1 n) L j : ℝ) := by
    by_contra! q
    exact not_lt_of_ge (sum_le_sum fun j _ => q j) t
  refine ⟨j,?_⟩
  intro i w y l
  let F := fun i y => replWeight L i y * (localProd f (Icc 1 n) (neighborAt L i y) j : ℝ)
  have z (i y) : 0 ≤ F i y := mul_nonneg (repl_pos _ _ _).le
    (Rat.cast_nonneg.mpr (prod_nonneg fun _ _ => v _ _ _))
  apply lt_of_le_of_lt _ g
  exact (single_le_sum (f := F i) (fun _ _ => z _ _) l).trans
    (single_le_sum (f := fun k => ∑ y ∈ alternatives n k L, F k y)
      (fun _ _ => sum_nonneg fun _ _ => z _ _) w)

end
end GraphCounts.BitLayer.OnePass.Cut
