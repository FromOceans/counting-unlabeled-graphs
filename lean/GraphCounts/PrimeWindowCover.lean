import GraphCounts.PrimeWindowCost
import GraphCounts.PrimeCertificate

/-! Outside the small indices and the large square divisors, the
squarefree part is large. Control it with a tilted multiplicative weight. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset

def windowWidth (q i : ℕ) := i/q+1
def windowSet (U k i d q : ℕ) :=
  (Icc 1 (U*2^(k-i))).filter fun t => 2^(k-i+windowFee d q) ≤
    tilt (ticket (windowWidth q i)) (smallPrimes (2^(q*windowWidth q i))) t

def windows (U k d q : ℕ) :=
  (range k).biUnion fun i => windowSet U k i d q

theorem window_cover (U k d₀ q₀ : ℕ) (vq : 0 < q₀)
    (h : ∀ i < k, 2^(2*k+windowWidth q₀ i*(k-i+windowFee d₀ q₀)) ≤ U) (u : 0 < U) :
    bins (U*2^k) ⊆ Icc 1 U ∪ bigSquares (U*2^k) (2^k) ∪ windows U k d₀ q₀ := by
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
    ⟨mem_Icc.mpr ⟨a,?_⟩,?_⟩⟩
  · apply Nat.le_of_mul_le_mul_right _ (show 0 < 2^i by positivity)
    rw [mul_assoc,← pow_add,Nat.sub_add_cancel hi.le,Nat.mul_comm t]
    exact (Nat.mul_le_mul_right _ low).trans g
  · by_contra! x
    have q := (Nat.primeFactors_mono d a.ne').trans smooth
    have sub : smallPrimes (2^(i+1)) ⊆ smallPrimes (2^(q₀*windowWidth q₀ i)) := by
      intro p hp
      obtain ⟨v,g⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨range_mono (Nat.succ_le_succ
        (Nat.pow_le_pow_right (by decide) (Nat.lt_mul_div_succ i vq))) v,g⟩
    have bound := (squarefree_lift (e := windowWidth q₀ i) (Nat.succ_pos _) z d
      (q.trans sub)).trans (Nat.pow_le_pow_left x.le _)
    apply y
    apply le_trans _ (h i hi)
    rw [← e,pow_add,Nat.mul_comm 2 k,pow_mul,Nat.mul_comm (windowWidth q₀ i),pow_mul]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (le_of_not_ge b) _) bound

end GraphCounts.BitLayer.OnePass.Cut
