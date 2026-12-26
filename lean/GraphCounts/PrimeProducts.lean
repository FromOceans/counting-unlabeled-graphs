import GraphCounts.PrimeBalance

/-! Bound collisions of ordered prime products through the size of
the support. Repeated factors are permitted. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset

variable {k m B L : ℕ}

def value (f : Slots k → ℕ) := ∏ i, f i
def ceilingBits (k m B L : ℕ) := floorBits k m B L + 2*k*L

theorem product_primes {f : Slots k → ℕ} (a : ∀ i, Nat.Prime (f i)) :
    (value f).primeFactors = univ.image f := by
  have g : 0 < value f := prod_pos fun i _ => (a i).pos
  ext p
  rw [Nat.mem_primeFactors,mem_image]
  constructor
  · rintro ⟨h,d,_⟩
    obtain ⟨i,hi,e⟩ := ((Nat.prime_iff.mp h).dvd_finset_prod_iff f).mp d
    exact ⟨i,hi,((Nat.prime_dvd_prime_iff_eq h (a i)).mp e).symm⟩
  · rintro ⟨i,hi,rfl⟩
    exact ⟨a i,dvd_prod_of_mem f hi,g.ne'⟩

theorem product_collisions (S : Finset (Slots k → ℕ)) (a : ∀ f ∈ S, ∀ i, Nat.Prime (f i)) :
    S.card ≤ (2*k)^(2*k)*(S.image value).card := by
  apply card_le_mul_card_image
  intro t ht
  obtain ⟨f,hf,rfl⟩ := mem_image.mp ht
  let T := Fintype.piFinset fun _ : Slots k => (value f).primeFactors
  have s : S.filter (fun g => value g = value f) ⊆ T := by
    intro g hg
    obtain ⟨h,e⟩ := mem_filter.mp hg
    apply Fintype.mem_piFinset.mpr
    intro i
    rw [← e,product_primes (a g h)]
    exact mem_image_of_mem _ (mem_univ _)
  apply (card_le_card s).trans
  have c : Fintype.card (Slots k) = 2*k := by simp [Slots,two_mul]
  unfold T
  rw [Fintype.card_piFinset,prod_const,card_univ,c,product_primes (a f hf)]
  exact Nat.pow_le_pow_left (card_image_le.trans_eq (by rw [card_univ,c])) _

theorem product_bound {z : Tags k m × Tags k m} {f : Slots k → ℕ}
    (v : f ∈ block B L z) (e : score z.1 = score z.2) :
    value f ≤ 2^ceilingBits k m B L := by
  have u : ∑ i, (B+label z i*L+L) = ceilingBits k m B L := by
    rw [sum_add_distrib,bits_sum B L e,sum_const,card_univ,Fintype.card_sum,
      Fintype.card_fin,smul_eq_mul,ceilingBits,two_mul]
  rw [← u,← prod_pow_eq_pow_sum]
  exact prod_le_prod' fun i _ => (band_mem (Fintype.mem_piFinset.mp v i)).2.2

theorem product_smooth {z : Tags k m × Tags k m} {f : Slots k → ℕ}
    (v : f ∈ block B L z) :
    0 < value f ∧ (word (value f)).headD 0 ≤ 2^(B+m*L+L) := by
  have a : ∀ i, Nat.Prime (f i) := fun i => (band_mem (Fintype.mem_piFinset.mp v i)).1
  have g : 0 < value f := prod_pos fun i _ => (a i).pos
  refine ⟨g,?_⟩
  rcases leading_factor g with e|⟨h,d⟩
  · rw [e]; exact Nat.zero_le _
  have u := Nat.mem_primeFactors.mpr ⟨h,d,g.ne'⟩
  rw [product_primes a] at u
  obtain ⟨i,_,hi⟩ := mem_image.mp u
  rw [← hi]
  apply (band_mem (Fintype.mem_piFinset.mp v i)).2.2.trans
  exact Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ (label_le z i)) _) _)

end GraphCounts.BitLayer.OnePass.Cut
