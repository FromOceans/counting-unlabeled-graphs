import GraphCounts.PrimeDivisors

/-! A dyadic estimate for the number of admissible tail products.
No asymptotics for smooth numbers or for primes are needed. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset

theorem divisor_subsets {a t : ℕ} (s : Squarefree a) (d : a ∣ t) (u : 0 < t) :
    2^a.primeFactors.card ≤ t.divisors.card := by
  rw [← card_powerset]
  have e (S : Finset ℕ) (h : S ∈ a.primeFactors.powerset) :
      (∏ p ∈ S, p).primeFactors = S :=
    Nat.primeFactors_prod (fun _ hp => Nat.prime_of_mem_primeFactors (mem_powerset.mp h hp))
  apply card_le_card_of_injOn (fun S => ∏ p ∈ S, p)
  · intro S h
    apply Nat.mem_divisors.mpr
    refine ⟨dvd_trans ?_ d,u.ne'⟩
    exact (prod_dvd_prod_of_subset _ _ (fun i => i) (mem_powerset.mp h)).trans
      (dvd_of_eq (Nat.prod_primeFactors_of_squarefree s))
  · intro S h T j r
    exact (e S h).symm.trans ((congrArg Nat.primeFactors r).trans (e T j))

theorem thin_cover (U k : ℕ) (z : (2^k)^(k+2) ≤ U) :
    bins (U*2^k) ⊆ Icc 1 U ∪ manyDivisors (U*2^k) (2^k) ∪ bigSquares (U*2^k) (2^k) := by
  intro t ht
  obtain ⟨l,a,r⟩ := mem_filter.mp ht
  have w := Nat.le_of_lt_succ (mem_range.mp l)
  obtain ⟨i,j,e,s⟩ := Nat.sq_mul_squarefree_of_pos' a
  have d : i+1 ∣ t := e ▸ (dvd_mul_left _ _)
  have c : (j+1)^2 ∣ t := e ▸ (dvd_mul_right _ _)
  by_cases b : 2^k ≤ j+1
  · apply mem_union.mpr
    right
    have g := (Nat.le_self_pow (show 2 ≠ 0 by decide) (j+1)).trans
      ((Nat.le_of_dvd a c).trans w)
    exact mem_biUnion.mpr ⟨j+1,mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le g),b⟩,
      mem_filter.mpr ⟨l,a.ne',c⟩⟩
  apply mem_union.mpr
  left
  by_cases y : k ≤ (i+1).primeFactors.card
  · exact mem_union.mpr (.inr (mem_filter.mpr ⟨l,(Nat.pow_le_pow_right (by decide) y).trans
      (divisor_subsets s d a)⟩))
  apply mem_union.mpr
  left
  apply mem_Icc.mpr
  refine ⟨a,?_⟩
  by_contra! h
  have f (p : ℕ) (hp : p ∈ (i+1).primeFactors) : p ≤ 2^k := by
    have m := (Nat.dvd_of_mem_primeFactors hp).trans d
    have x : p*t ≤ U*2^k := r ⟨p,Nat.lt_succ_of_le (Nat.le_of_dvd a m)⟩
      (Nat.prime_of_mem_primeFactors hp) m
    by_contra! v
    rw [Nat.mul_comm U] at x
    exact (not_lt_of_ge x) ((Nat.mul_le_mul_right U v.le).trans_lt
      (Nat.mul_lt_mul_of_pos_left h (Nat.prime_of_mem_primeFactors hp).pos))
  have m : i+1 ≤ (2^k)^k := by
    calc
      _ = ∏ p ∈ (i+1).primeFactors, p := (Nat.prod_primeFactors_of_squarefree s).symm
      _ ≤ ∏ _ ∈ (i+1).primeFactors, 2^k := prod_le_prod' f
      _ ≤ _ := by rw [prod_const]; exact Nat.pow_le_pow_right (by positivity) (le_of_not_ge y)
  apply (not_le_of_gt h)
  apply le_trans _ z
  rw [← e,pow_add,Nat.mul_comm]
  exact Nat.mul_le_mul m (Nat.pow_le_pow_left (le_of_not_ge b) 2)

theorem bins_bound (U k : ℕ) (z : (2^k)^(k+2) ≤ U) :
    (bins (U*2^k)).card ≤ (2*(U*2^k).size+1)*U := by
  have aux {a : ℕ} (h : a * 2^k ≤ (U*2^k).size * (U*2^k)) :
      a ≤ (U*2^k).size * U := by
    rw [← mul_assoc] at h
    exact Nat.le_of_mul_le_mul_right h (by positivity)
  have x := aux (many_bound (U*2^k) (2^k))
  have y := aux (square_count (U*2^k) (2^k))
  apply (card_le_card (thin_cover U k z)).trans
  apply (card_union_le _ _).trans
  apply (Nat.add_le_add_right (card_union_le _ _) _).trans
  rw [show (Icc 1 U).card = U by simp,add_mul,one_mul,mul_assoc]
  omega

end GraphCounts.BitLayer.OnePass.Cut
