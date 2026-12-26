import GraphCounts.PrimeDownCharge

/-! Assign each term to a partition on which it attains its peak.
A missed partition must draw on many small terms. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset Decode
open scoped Classical
noncomputable section


variable {n s : ℕ} {f : Fin s → ℕ → ℕ → ℚ} {ε : ℚ} {p q : Nat.Partition n}

theorem owner_budget (h : TestsWithin n ε f) (a : 0 ≤ ε) (v : 2 ≤ n)
    (b : ∀ j i k, 0 ≤ f j i k) (q : Fin s → Nat.Partition n)
    (p : Nat.Partition n) (m : ∀ j, p ≠ q j) :
    ∑ j, termAt f p j * termAt f (q j) j ≤ ((n-1:ℕ):ℚ)*ε^2 := by
  apply (sum_le_sum (fun j _ => cross_charge h v b (m j) j)).trans
  rw [← sum_mul,sq,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (down_total h a v p) a

theorem owners_miss (q : Fin s → Nat.Partition n)
    (k : s < Fintype.card (Nat.Partition n)) :
    ∃ p, ∀ j, p ≠ q j := by
  by_contra! z
  have t : Function.Surjective q := fun p => by
    obtain ⟨j,l⟩ := z p
    exact ⟨j,l.symm⟩
  exact not_le_of_gt k (by simpa using Fintype.card_le_of_surjective q t)

theorem valid_total (h : TestsWithin n ε f) (p : Nat.Partition n) :
    1-ε ≤ ∑ j, termAt f p j := by
  have t := h _ (parts_menu p)
  rw [Multiset.sum_toList,p.parts_sum,if_pos rfl,abs_le] at t
  change 1-ε ≤ productValue f n p.parts.toList
  linarith

theorem missed_squares (h : TestsWithin n ε f) (a : 0 ≤ ε) (v : 2 ≤ n)
    (b : ∀ j i k, 0 ≤ f j i k) (k : s < Fintype.card (Nat.Partition n)) :
    ∃ p : Nat.Partition n, 1-ε ≤ ∑ j, termAt f p j ∧
      (∑ j, termAt f p j ^ 2) ≤ ((n-1:ℕ):ℚ)*ε^2 := by
  choose q _ z using fun j : Fin s => exists_max_image univ
    (fun p : Nat.Partition n => termAt f p j) ⟨hub n,mem_univ _⟩
  obtain ⟨p,m⟩ := owners_miss q k
  refine ⟨p,valid_total h p,?_⟩
  apply le_trans _ (owner_budget h a v b q p m)
  apply sum_le_sum
  intro j _
  rw [sq]
  exact mul_le_mul_of_nonneg_left (z j p (mem_univ _)) (prod_nonneg fun _ _ => b _ _ _)

theorem anchored_necessary (h : TestsWithin n ε f) (a : 0 ≤ ε) (v : 2 ≤ n)
    (b : ∀ j i k, 0 ≤ f j i k) (k : s < Fintype.card (Nat.Partition n))
    {τ : ℚ} (d : 0 ≤ τ) (y : ∀ j, ∃ p : Nat.Partition n, τ ≤ termAt f p j) :
    τ*(1-ε) ≤ ((n-1:ℕ):ℚ)*ε^2 := by
  choose q z using y
  obtain ⟨p,m⟩ := owners_miss q k
  apply (mul_le_mul_of_nonneg_left (valid_total h p) d).trans
  apply le_trans _ (owner_budget h a v b q p m)
  rw [mul_sum]
  apply sum_le_sum
  intro j _
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (z j) (prod_nonneg fun _ _ => b _ _ _)

theorem anchored_sharp (h : TestsWithin n ε f) (a : 0 ≤ ε) (v : 2 ≤ n)
    (b : ∀ j i k, 0 ≤ f j i k) (k : s < Fintype.card (Nat.Partition n))
    (l : ε ≤ 1) (y : ∀ j, ∃ p : Nat.Partition n, 1-ε ≤ termAt f p j) :
    (1-ε)^2 ≤ ((n-1:ℕ):ℚ)*ε^2 := by
  rw [sq]
  exact anchored_necessary h a v b k (sub_nonneg.mpr l) y

end
end GraphCounts.BitLayer.OnePass.Cut
