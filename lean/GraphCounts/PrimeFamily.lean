import GraphCounts.PrimeProducts

namespace GraphCounts.BitLayer.OnePass.Cut
open Finset

def family (B L : ℕ) {k m : ℕ} (S : Finset (Tags k m)) :=
  (S ×ˢ S).biUnion (block B L)

variable {k m B L : ℕ}

theorem family_size (S : Finset (Tags k m)) (a : 3 ≤ B+L) (v : 4*(B+m*L+L) ≤ 2^L)
    (h : ∀ x ∈ S, ∀ y ∈ S, score x = score y) :
    S.card^2 * 2^floorBits k m B L ≤ (family B L S).card := by
  have d : (↑(S ×ˢ S) : Set (Tags k m × Tags k m)).PairwiseDisjoint (block B L) :=
    fun _ _ _ _ e => block_disjoint _ _ e
  rw [family,card_biUnion d,sq,← card_product]
  rw [show (S ×ˢ S).card * 2^floorBits k m B L =
      ∑ _ ∈ S ×ˢ S, 2^floorBits k m B L by simp]
  apply sum_le_sum
  intro z hz
  obtain ⟨x,y⟩ := mem_product.mp hz
  exact block_size a v (h _ x _ y)

def demand (k m B L : ℕ) := (m+1)^(2*k)*2^floorBits k m B L
def lossFactor (k m : ℕ) := (k*m+1)^2 * (2*k)^(2*k)

theorem smooth_family (k m B L : ℕ) (a : 3 ≤ B+L) (v : 4*(B+m*L+L) ≤ 2^L) :
    ∃ T : Finset ℕ, demand k m B L ≤ lossFactor k m * T.card ∧
      ∀ t ∈ T, 0 < t ∧ t ≤ 2^ceilingBits k m B L ∧
        (word t).headD 0 ≤ 2^(B+m*L+L) := by
  obtain ⟨S,u,h⟩ := balanced k m
  let W := family B L S
  have p : ∀ f ∈ W, ∀ i, Nat.Prime (f i) := by
    intro f hf i
    obtain ⟨z,_,b⟩ := mem_biUnion.mp hf
    exact (band_mem (Fintype.mem_piFinset.mp b i)).1
  refine ⟨W.image value,?_,?_⟩
  · have b := (family_size S a v h).trans (product_collisions W p)
    rw [demand,Nat.mul_comm 2 k,pow_mul,lossFactor]
    apply (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left u 2)).trans
    apply le_trans _ (show (k*m+1)^2*((2*k)^(2*k)*(W.image value).card) ≤ _
      from le_of_eq (by ring))
    apply le_trans _ (Nat.mul_le_mul_left ((k*m+1)^2) b)
    exact le_of_eq (by ring)
  · intro t ht
    obtain ⟨f,hf,rfl⟩ := mem_image.mp ht
    obtain ⟨z,hz,b⟩ := mem_biUnion.mp hf
    obtain ⟨x,y⟩ := mem_product.mp hz
    obtain ⟨pos,l⟩ := product_smooth b
    exact ⟨pos,product_bound b (h _ x _ y),l⟩

end GraphCounts.BitLayer.OnePass.Cut
