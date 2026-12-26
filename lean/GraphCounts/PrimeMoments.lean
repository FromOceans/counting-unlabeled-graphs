import GraphCounts.PrimeHarmonic

/-! Factorial saving from repeatedly marking a distinct prime divisor.
Dividing by the marked prime loses at most one distinct divisor. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset

def rich (X Y k : ℕ) := (Icc 1 X).filter fun t =>
  t.primeFactors ⊆ smallPrimes Y ∧ k ≤ t.primeFactors.card

theorem divide_marked (X Y k p : ℕ) :
    ((rich X Y (k+1)).filter fun t => p ∈ t.primeFactors).card ≤ (rich (X/p) Y k).card := by
  apply card_le_card_of_injOn (fun t => t/p)
  · intro t h
    obtain ⟨a,b⟩ := mem_filter.mp h
    obtain ⟨v,u,l⟩ := mem_filter.mp a
    obtain ⟨x,z⟩ := mem_Icc.mp v
    obtain ⟨g,d,w⟩ := Nat.mem_primeFactors.mp b
    have c := Nat.div_pos (Nat.le_of_dvd x d) g.pos
    have y : t.primeFactors = {p} ∪ (t/p).primeFactors := by
      conv_lhs => rw [← Nat.mul_div_cancel' d]
      rw [Nat.primeFactors_mul g.ne_zero c.ne',g.primeFactors]
    have e := (card_union_le ({p} : Finset ℕ) (t/p).primeFactors)
    rw [← y,card_singleton] at e
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨c,Nat.div_le_div_right z⟩,
      (Nat.primeFactors_mono (Nat.div_dvd_of_dvd d) w).trans u,by dsimp; omega⟩
  · intro s a t b e
    have u := Nat.dvd_of_mem_primeFactors (mem_filter.mp a).2
    have v := Nat.dvd_of_mem_primeFactors (mem_filter.mp b).2
    exact (Nat.mul_div_cancel' u).symm.trans
      ((congrArg (p * ·) e).trans (Nat.mul_div_cancel' v))

theorem count_marks (X Y k : ℕ) :
    (k+1)*(rich X Y (k+1)).card ≤ ∑ p ∈ smallPrimes Y, (rich (X/p) Y k).card := by
  apply le_trans _ (sum_le_sum fun p _ => divide_marked X Y k p)
  simp only [card_filter]
  rw [sum_comm]
  rw [show (k+1)*(rich X Y (k+1)).card = ∑ _ ∈ rich X Y (k+1), (k+1) by
    simp [mul_comm]]
  apply sum_le_sum
  intro t ht
  obtain ⟨_,v,l⟩ := mem_filter.mp ht
  rw [← card_filter]
  apply l.trans
  exact card_le_card fun _ hp => mem_filter.mpr ⟨v hp,hp⟩

theorem factorial_bound (X b k : ℕ) :
    k.factorial*(rich X (2^b) k).card ≤ (4*b.size+1)^k * X := by
  induction k generalizing X with
  | zero =>
    simp only [Nat.factorial_zero,one_mul,pow_zero]
    exact (card_le_card (filter_subset _ _)).trans_eq (by simp)
  | succ k ih =>
    rw [Nat.factorial_succ,mul_comm (k+1),mul_assoc,pow_succ,mul_assoc]
    apply (Nat.mul_le_mul_left _ (count_marks X (2^b) k)).trans
    rw [mul_sum]
    apply (sum_le_sum (fun p _ => ih (X/p))).trans
    rw [← mul_sum]
    exact Nat.mul_le_mul_left _ (prime_sum X b)

end GraphCounts.BitLayer.OnePass.Cut
