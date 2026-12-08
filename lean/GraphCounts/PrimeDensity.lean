import GraphCounts.PrimeBuckets

/-! Retain the contribution of the upper prime band in the central
binomial coefficient argument for Bertrand's postulate. -/
namespace GraphCounts.Decode
open Nat Finset

theorem central_band_bound (n : ℕ) (hn : 2 < n) :
    n.centralBinom ≤ (2*n)^sqrt (2*n) * 4^(2*n/3) *
      (2*n)^(primeBand (n+1) (2*n+1)).card := by
  let f := fun p => p ^ n.centralBinom.factorization p
  let A := initialPrimes (2*n/3+1)
  let B := primeBand (n+1) (2*n+1)
  have hp : 0 < 2*n := by omega
  have hf (p : ℕ) : f p ≤ 2*n := pow_factorization_choose_le hp
  have eq : n.centralBinom = ∏ p ∈ A ∪ B, f p := by
    rw [← prod_pow_factorization_centralBinom]
    symm
    apply prod_subset
    · intro p h
      simp only [A,B,initialPrimes,primeBand,mem_union,mem_sdiff,mem_filter,mem_range] at h
      rw [mem_range]; omega
    intro p h he
    unfold f
    by_cases pr : p.Prime
    · simp only [A,B,initialPrimes,primeBand,mem_union,mem_sdiff,mem_filter,mem_range,
        pr,and_true] at he
      rw [mem_range] at h
      rw [factorization_centralBinom_of_two_mul_self_lt_three_mul hn
        (show p ≤ n by omega) (by omega),pow_zero]
    · rw [factorization_eq_zero_of_non_prime _ pr,pow_zero]
  have hd : Disjoint A B := by
    apply disjoint_left.mpr
    intro p ha hb
    have := mem_range.mp (mem_filter.mp ha).1
    have := (mem_band.mp hb).1
    omega
  rw [eq,prod_union hd]
  apply Nat.mul_le_mul
  · rw [← prod_filter_mul_prod_filter_not A (· ≤ sqrt (2*n))]
    apply Nat.mul_le_mul
    · apply (prod_le_prod' (fun p _ => hf p)).trans
      rw [prod_const]
      apply Nat.pow_le_pow_right hp
      have sub : A.filter (· ≤ sqrt (2*n)) ⊆ Icc 1 (sqrt (2*n)) := by
        intro p h
        obtain ⟨ha,hl⟩ := mem_filter.mp h
        exact mem_Icc.mpr ⟨(mem_filter.mp ha).2.pos,hl⟩
      simpa using card_le_card sub
    · apply le_trans _ (primorial_le_4_pow (2*n/3))
      apply le_trans _ (show (∏ p ∈ A, p) ≤ primorial (2*n/3) from le_rfl)
      apply le_trans _ (prod_le_prod_of_subset_of_one_le' (filter_subset (fun p => ¬ p ≤ sqrt (2*n)) A)
        (fun p h _ => (mem_filter.mp h).2.pos))
      apply prod_le_prod'
      intro p h
      obtain ⟨ha,hl⟩ := mem_filter.mp h
      exact (Nat.pow_le_pow_right (mem_filter.mp ha).2.pos
        (Nat.factorization_choose_le_one (sqrt_lt'.mp (not_le.mp hl)))).trans (pow_one p).le
  · simpa using (prod_le_prod' (s := B) (fun p _ => hf p))

theorem band_density {n t : ℕ} (hn : 4 ≤ n)
    (budget : n * ((2*n)^sqrt (2*n) * 4^(2*n/3) * (2*n)^t) ≤ 4^n) :
    t < (primeBand (n+1) (2*n+1)).card := by
  by_contra! h
  have he := Nat.four_pow_lt_mul_centralBinom n (by omega)
  exact (not_lt_of_ge budget) (he.trans_le (Nat.mul_le_mul_left n
    ((central_band_bound n (by omega)).trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by omega) h)))))

theorem power_band_density (t : ℕ) (ht : 8*(2*t+1) ≤ 2^t) :
    let n := 2^(2*t)
    2^t < (primeBand (n+1) (2*n+1)).card := by
  let n := 2^(2*t)
  have hn : n = 2^t * 2^t := by unfold n; rw [two_mul,pow_add]
  have ha : 8 ≤ 2^t := by omega
  have hn' : 4 ≤ n := by nlinarith
  have hs : sqrt (2*n) ≤ 2*2^t := by
    have h := Nat.sqrt_le (2*n)
    nlinarith
  apply band_density hn'
  have h2 : 2*n = 2^(2*t+1) := by rw [pow_succ,mul_comm]
  change n * ((2*n)^sqrt (2*n) * 4^(2*n/3) * (2*n)^(2^t)) ≤ 4^n
  have e : 2*t + (2*t+1)*sqrt (2*n) + 2*(2*n/3) + (2*t+1)*2^t ≤ 2*n := by
    have h := Nat.mul_le_mul_right (2^t) ht
    have g := Nat.mul_le_mul_left (2*t+1) hs
    have hh := Nat.mul_le_mul_left (2*t+1) ha
    nlinarith [Nat.div_mul_le_self (2*n) 3]
  calc
    _ = 2^(2*t) * ((2^(2*t+1))^sqrt (2*n) * (2^2)^(2*n/3) * (2^(2*t+1))^(2^t)) := by
      rw [← h2]; rfl
    _ ≤ _ := by
      rw [show (4 : ℕ) = 2^2 by decide]
      simp only [← pow_mul,← pow_add]
      apply Nat.pow_le_pow_right (by decide)
      omega

theorem dyadic_narrow_band {t D m : ℕ} (ht : 8*(2*t+1) ≤ 2^t)
    (hd : 0 < D) (dv : D ∣ 2^(2*t)) (hm : D*m ≤ 2^t) :
    let X := 2^(2*t)
    ∃ l r, X ≤ l ∧ l ≤ r ∧ r ≤ 2*X ∧ D*r ≤ (D+1)*l ∧ (primeBand l r).card = m := by
  let X := 2^(2*t)
  have hx : 1 < X := by
    have h : 8 ≤ 2^t := by omega
    unfold X
    rw [two_mul,pow_add]
    nlinarith
  apply narrow_band hd
  change D*m < (primeBand X (X+D*(X/D))).card
  rw [Nat.mul_div_cancel' dv,← two_mul]
  apply lt_of_le_of_lt hm
  apply lt_of_lt_of_le (power_band_density t ht)
  apply card_le_card
  intro x h
  obtain ⟨hl,hu,hp⟩ := mem_band.mp h
  change X+1 ≤ x at hl
  change x < 2*X+1 at hu
  have ne : x ≠ 2*X := by
    intro e
    have := hp.eq_one_or_self_of_dvd 2 (by rw [e]; exact dvd_mul_right _ _)
    omega
  exact mem_band.mpr ⟨by omega,by omega,hp⟩

end GraphCounts.Decode
