import GraphCounts.PrimeException

/-! Both sides of the cache estimate now use the same partition count.
The extra primes past n contribute only the empty partition. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset

def candidates (n : ℕ) := (range (n+6)).filter (fun p => Nat.Prime p ∧ 5 ≤ p)

noncomputable def principal (n : ℕ) :=
  (candidates n).sup fun p => (smoothBags n p p).card

theorem principal_pos (n : ℕ) : 0 < principal n := by
  have a : 5 ∈ candidates n := mem_filter.mpr ⟨mem_range.mpr (by omega),by decide⟩
  have b : (0 : Histogram) ∈ smoothBags n 5 5 :=
    (smooth_mem (by decide)).mpr (by simp)
  exact lt_of_lt_of_le (card_pos.mpr ⟨_,b⟩)
    (le_sup (f := fun p => (smoothBags n p p).card) a)

theorem principal_lower (n m : ℕ) :
    principal n ≤ (n+1)*(evaluate n m).2.size := by
  apply Finset.sup_le
  intro p hp
  obtain ⟨_,g,v⟩ := mem_filter.mp hp
  exact smooth_lower n m g v

theorem peak_le (n X : ℕ) : peak n ≤ principal n * squareCost (4*n) X := by
  apply Finset.sup_le
  intro p hp
  have t := mem_range.mp hp
  split
  · exact Nat.zero_le _
  next b =>
    have v := Nat.pos_of_ne_zero b
    by_cases h : 5 ≤ p
    · obtain ⟨r,g,y,u,s⟩ := below_prime n h
      have a : r ∈ candidates n := mem_filter.mpr ⟨mem_range.mpr (by omega),g,y⟩
      apply ((card_le_card s).trans (split_bags n g.pos)).trans
      apply Nat.mul_le_mul (le_sup (f := fun p => (smoothBags n p p).card) a)
      apply le_trans _ (square_bound (4*n) X g.pos)
      apply card_le_card
      intro R z
      have k := Nat.mul_pos g.pos g.pos
      obtain ⟨d,c⟩ := (smooth_mem k).mp z
      exact (smooth_mem k).mpr ⟨by omega,c⟩
    · apply le_trans _ (Nat.le_mul_of_pos_left _ (principal_pos n))
      apply le_trans _ (square_bound (4*n) X v)
      apply card_le_card
      intro R z
      obtain ⟨d,c⟩ := (smooth_mem v).mp z
      apply (smooth_mem (Nat.mul_pos v v)).mpr
      rw [mul_assoc]
      exact ⟨Nat.mul_le_mul (by omega) d,c⟩

def errorFactor (n X : ℕ) := squareCost (4*n) X * overhead n X

theorem cache_sandwich (n m X : ℕ) :
    principal n ≤ (n+1)*(evaluate n m).2.size ∧
    (evaluate n m).2.size ≤ (n+3)*(principal n * errorFactor n X) + (n+1)^2 := by
  refine ⟨principal_lower n m,(cache_upper n m X).trans ?_⟩
  rw [errorFactor,← mul_assoc (principal n)]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (peak_le n X))) _

theorem calls_sandwich (n m X : ℕ) :
    principal n ≤ (n+1)*calls n m ∧
    calls n m ≤ 1+((n+3)*(principal n * errorFactor n X) + (n+1)^2)*(n+1) := by
  obtain ⟨u,v⟩ := cache_sandwich n m X
  refine ⟨u.trans (Nat.mul_le_mul_left _ ?_),
    (calls_size n m).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ v) _)⟩
  rw [calls_eq,← Std.HashMap.length_keys,
    ← List.toFinset_card_of_nodup Std.HashMap.nodup_keys,card_eq_sum_ones]
  exact (sum_le_sum (fun _ _ => Nat.succ_pos _)).trans (Nat.le_add_left _ _)

end GraphCounts.BitLayer.OnePass.Cut
