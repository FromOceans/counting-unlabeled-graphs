import GraphCounts.PrimeMoments

/-! Split at the bit length of the largest prime factor. The same
integer cannot be both large and divisible by a very large prime
while satisfying the index budget. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset

def strata (U k : ℕ) (r : ℕ → ℕ) :=
  (range k).biUnion fun i => rich (U*2^(k-i)) (2^(i+1)) (r i)

theorem strata_cover (U k : ℕ) (r : ℕ → ℕ)
    (h : ∀ i < k, 2^(2*k+(i+1)*r i) ≤ U) (u : 0 < U) :
    bins (U*2^k) ⊆ Icc 1 U ∪ bigSquares (U*2^k) (2^k) ∪ strata U k r := by
  intro t ht
  obtain ⟨l,a,v⟩ := mem_filter.mp ht
  have w := Nat.le_of_lt_succ (mem_range.mp l)
  obtain ⟨s,j,e,z⟩ := Nat.sq_mul_squarefree_of_pos' a
  have d : s+1 ∣ t := e ▸ (dvd_mul_left _ _)
  have c : (j+1)^2 ∣ t := e ▸ (dvd_mul_right _ _)
  apply mem_union.mpr
  by_cases b : 2^k ≤ j+1
  · left
    have g := (Nat.le_self_pow (show 2 ≠ 0 by decide) (j+1)).trans
      ((Nat.le_of_dvd a c).trans w)
    exact mem_union.mpr (.inr (mem_biUnion.mpr ⟨j+1,
      mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le g),b⟩,mem_filter.mpr ⟨l,a.ne',c⟩⟩))
  by_cases y : t ≤ U
  · exact .inl (mem_union.mpr (.inl (mem_Icc.mpr ⟨a,y⟩)))
  right
  have f : 1 < t := by omega
  let p := (word t).headD 0
  have m : 2 ≤ p := first_large f
  have g : p*t ≤ U*2^k := by
    rcases leading_factor a with o|⟨o,q⟩
    · exact ((show p ≠ 0 by omega) o).elim
    exact v ⟨p,Nat.lt_succ_of_le (Nat.le_of_dvd a q)⟩ o q
  have small : p < 2^k := by
    by_contra! x
    rw [Nat.mul_comm U] at g
    exact (not_lt_of_ge g) ((Nat.mul_le_mul_right U x).trans_lt
      (Nat.mul_lt_mul_of_pos_left (lt_of_not_ge y) (by omega)))
  let i := p.size-1
  have ip := Nat.size_pos.mpr (show 0 < p by omega)
  have hi : i < k := by have := Nat.size_le.mpr small; unfold i; omega
  have low : 2^i ≤ p := Nat.lt_size.mp (by unfold i; omega)
  have high : p < 2^(i+1) := Nat.size_le.mp (by unfold i; omega)
  have smooth : t.primeFactors ⊆ smallPrimes (2^(i+1)) := by
    intro q hq
    obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp hq
    have le : q ≤ p := le_of_not_gt fun lt =>
      below_head (word_valid t) lt pr (by rw [word_prod a]; exact dv)
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),pr⟩
  refine mem_biUnion.mpr ⟨i,mem_range.mpr hi,mem_filter.mpr
    ⟨mem_Icc.mpr ⟨a,?_⟩,smooth,?_⟩⟩
  · apply Nat.le_of_mul_le_mul_right _ (show 0 < 2^i by positivity)
    rw [mul_assoc,← pow_add,Nat.sub_add_cancel hi.le,Nat.mul_comm t]
    exact (Nat.mul_le_mul_right _ low).trans g
  · by_contra! x
    have q := (Nat.primeFactors_mono d a.ne').trans smooth
    have bound : s+1 ≤ (2^(i+1))^(r i) := by
      calc
        _ = ∏ p ∈ (s+1).primeFactors, p := (Nat.prod_primeFactors_of_squarefree z).symm
        _ ≤ ∏ _ ∈ (s+1).primeFactors, 2^(i+1) :=
          prod_le_prod' fun _ hp => Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp (q hp)).1)
        _ ≤ _ := by
          rw [prod_const]
          exact Nat.pow_le_pow_right (by positivity)
            ((card_le_card (Nat.primeFactors_mono d a.ne')).trans x.le)
    apply y
    apply le_trans _ (h i hi)
    rw [← e,pow_add,Nat.mul_comm 2 k,pow_mul,pow_mul]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (le_of_not_ge b) _) bound

end GraphCounts.BitLayer.OnePass.Cut
