import GraphCounts.PrimeNeighborPeak

/-! Different partitions cannot share a weighted peak. This raises the
stability threshold from inverse partition number to inverse order. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset Decode
open scoped Classical
noncomputable section


variable {n s : ℕ} {f : Fin s → ℕ → ℕ → ℚ} {ε : ℚ} {D T : Finset ℕ} {L : List ℕ}

theorem repl_cancel (L K : List ℕ) (i : ℕ) :
    replWeight L i (K.count i) * replWeight K i (L.count i) = 1 := by
  unfold replWeight
  rw [div_mul_div_comm,mul_comm (tiltCount (K.count i)),div_self]
  exact mul_ne_zero (tilt_pos _).ne' (tilt_pos _).ne'

theorem linear_stability (h : TestsWithin n ε f) (a : 0 ≤ ε) (b : (6*(n:ℚ)+1)*ε < 1)
    (v : ∀ j i k, 0 ≤ f j i k) :
    Fintype.card (Nat.Partition n) ≤ s := by
  have t (p : Nat.Partition n) : p.parts.toList.sum = n := by
    rw [Multiset.sum_toList,p.parts_sum]
  choose r c using fun p : Nat.Partition n => peak_at h a b v (parts_menu p) (t p)
  have inj : Function.Injective r := by
    intro p q z
    by_contra ne
    obtain ⟨i,w⟩ : ∃ i, p.parts.toList.count i ≠ q.parts.toList.count i := by
      by_contra! e
      exact ne (Nat.Partition.ext (by simpa using Multiset.coe_eq_coe.mpr (List.perm_iff_count.mpr e)))
    have m : i ∈ Icc 1 n := by
      by_contra l
      exact w ((menu_zero (parts_menu p) l).trans (menu_zero (parts_menu q) l).symm)
    have e := c p i m (q.parts.toList.count i)
      (mem_erase.mpr ⟨w.symm,menu_count_bound (parts_menu q) (t q) m⟩)
    have g := c q i m (p.parts.toList.count i)
      (mem_erase.mpr ⟨w,menu_count_bound (parts_menu p) (t p) m⟩)
    rw [z] at e
    have k (L K : List ℕ) :
        0 ≤ replWeight L i (K.count i) *
          (localProd f (Icc 1 n) (neighborAt L i (K.count i)) (r q) : ℝ) :=
      mul_nonneg (repl_pos _ _ _).le (Rat.cast_nonneg.mpr (prod_nonneg fun _ _ => v _ _ _))
    have y := mul_lt_mul_of_le_of_lt_of_nonneg_of_pos e.le g (k _ _)
      (lt_of_le_of_lt (k _ _) e)
    rw [mul_mul_mul_comm,repl_cancel,one_mul,← Rat.cast_mul,← Rat.cast_mul] at y
    have same (L K : List ℕ) : neighborAt L i (K.count i) = exchange i L K := by
      simp [neighborAt,exchange]
    rw [same,same,exchange_product] at y
    exact (lt_irrefl _ y)
  simpa using Fintype.card_le_of_injective r inj

theorem positive_plateau (n : ℕ) (a : 0 ≤ ε) (b : (6*(n:ℚ)+1)*ε < 1) :
    (∃ f : Fin (Fintype.card (Nat.Partition n)) → ℕ → ℕ → ℚ,
      (∀ j i k, 0 ≤ f j i k) ∧ TestsWithin n ε f) ∧
    ∀ {s : ℕ} (f : Fin s → ℕ → ℕ → ℚ), (∀ j i k, 0 ≤ f j i k) →
      TestsWithin n ε f → Fintype.card (Nat.Partition n) ≤ s := by
  obtain ⟨f,v,h⟩ := positive_test n
  exact ⟨⟨f,v,fun L r => by rw [h L r,sub_self,abs_zero]; exact a⟩,
    fun _ w g => linear_stability g a b w⟩

end
end GraphCounts.BitLayer.OnePass.Cut
