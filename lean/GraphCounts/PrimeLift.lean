import GraphCounts.PrimeSavings

/-! Charge a deep index with a large prime factor to many ordinary
indices. A given ordinary index has at most bitlength(X) preimages. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset

def smallPrimes (Y : ℕ) := (range (Y+1)).filter Nat.Prime

def smoothPart (X Y : ℕ) := (Icc 1 X).filter fun t =>
  ∀ p : Fin (t+1), Nat.Prime p.val → p.val ∣ t → p.val ≤ Y

variable {X Y t r : ℕ}

theorem deep_factor (h : t ∈ deepBins X) {p : ℕ} (g : Nat.Prime p) (d : p ∣ t) :
    p*(p*t) ≤ X := by
  have a := (mem_filter.mp h).1
  have b := (mem_filter.mp a).2.1
  exact (mem_filter.mp h).2 ⟨p,Nat.lt_succ_of_le (Nat.le_of_dvd b d)⟩ g d

theorem deep_large (h : t ∈ deepBins X \ smoothPart X Y) :
    ∃ p, Nat.Prime p ∧ p ∣ t ∧ Y < p := by
  obtain ⟨a,b⟩ := mem_sdiff.mp h
  have u := mem_filter.mp (mem_filter.mp a).1
  by_contra! v
  apply b
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨u.2.1,Nat.le_of_lt_succ (mem_range.mp u.1)⟩,
    fun p => v p.val⟩

theorem lift_index (h : t ∈ deepBins X \ smoothPart X Y) (g : r ∈ smallPrimes Y) :
    r*t ∈ bins X := by
  obtain ⟨p,hp,dp,l⟩ := deep_large h
  have u := (mem_sdiff.mp h).1
  obtain ⟨a,b⟩ := mem_filter.mp g
  have k : r ≤ p := (Nat.le_of_lt_succ (mem_range.mp a)).trans l.le
  have s := (Nat.mul_le_mul_left p (Nat.mul_le_mul_right t k)).trans (deep_factor u hp dp)
  have z := (mem_filter.mp (mem_filter.mp u).1).2.1
  refine mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
    ((Nat.le_mul_of_pos_left _ hp.pos).trans s)),Nat.mul_pos b.pos z,?_⟩
  intro y hy dy
  by_cases e : y.val ≤ p
  · exact (Nat.mul_le_mul_right _ e).trans s
  have d : y.val ∣ t := (hy.dvd_mul.mp dy).resolve_left (fun f =>
    e (((Nat.prime_dvd_prime_iff_eq hy b).mp f).trans_le k))
  exact (Nat.mul_le_mul_left y.val (Nat.mul_le_mul_right t (k.trans (le_of_not_ge e)))).trans
    (deep_factor u hy d)

theorem factor_count (h : t ∈ bins X) : t.primeFactorsList.toFinset.card ≤ X.size := by
  obtain ⟨a,b,_⟩ := mem_filter.mp h
  have l := length_prod (word_valid t)
  rw [word_prod b,word,List.length_reverse] at l
  apply (List.toFinset_card_le _).trans
  exact le_of_not_gt fun e =>
    (Nat.not_lt_of_ge (Nat.le_of_lt_succ (mem_range.mp a))) ((Nat.size_le.mp e.le).trans_le l)

theorem lifted_count (X Y : ℕ) :
    (deepBins X \ smoothPart X Y).card * (smallPrimes Y).card ≤ (bins X).card * X.size := by
  let S := (bins X).sigma (fun t => t.primeFactorsList.toFinset)
  let f := fun a : ℕ × ℕ => (⟨a.2*a.1,a.2⟩ : Σ _ : ℕ, ℕ)
  rw [← card_product]
  apply le_trans (b := S.card)
  · apply card_le_card_of_injOn f
    · rintro ⟨t,r⟩ h
      obtain ⟨u,v⟩ := mem_product.mp h
      have e := lift_index u v
      have k := (mem_filter.mp e).2.1
      exact mem_sigma.mpr ⟨e,List.mem_toFinset.mpr ((Nat.mem_primeFactorsList k.ne').mpr
        ⟨(mem_filter.mp v).2,dvd_mul_right _ _⟩)⟩
    · rintro ⟨t,r⟩ h ⟨s,q⟩ _ e
      have b : r = q := congrArg (fun a => a.2) e
      subst q
      have u : r*t = r*s := congrArg Sigma.fst e
      have z : Nat.Prime r := (mem_filter.mp (mem_product.mp h).2).2
      rw [Nat.mul_left_cancel z.pos u]
  · unfold S
    rw [card_sigma]
    simpa only [nsmul_eq_mul] using sum_le_card_nsmul (bins X)
      (fun t => t.primeFactorsList.toFinset.card) X.size (fun _ h => factor_count h)

theorem deep_count (X Y : ℕ) (h : 0 < (smallPrimes Y).card) :
    (deepBins X).card ≤ (smoothPart X Y).card + (bins X).card * X.size / (smallPrimes Y).card := by
  have a := (Nat.le_div_iff_mul_le h).mpr (lifted_count X Y)
  have b := card_le_card (inter_subset_right (s₁ := deepBins X) (s₂ := smoothPart X Y))
  have c := card_sdiff_add_card_inter (deepBins X) (smoothPart X Y)
  omega

end GraphCounts.BitLayer.OnePass.Cut
