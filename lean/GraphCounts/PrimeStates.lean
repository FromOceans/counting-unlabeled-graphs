import GraphCounts.PrimeSchedule

namespace GraphCounts.BitLayer.OnePass.Cut
open Finset Decode

theorem length_prod {q : Word} (h : Valid q) : 2^q.length ≤ q.prod := by
  induction q with
  | nil => simp
  | cons p q ih =>
    rw [List.length_cons,pow_succ',List.prod_cons]
    exact Nat.mul_le_mul (head_prime h).two_le (ih (tail_valid h))

theorem boundary_size {B t : ℕ} {P Q : List ℕ} (e : BulkDP.order B = P ++ t::Q) :
    (boundary t).length < (B+4).size := by
  have g : t ∈ BulkDP.order B := by rw [e]; simp
  have p : (BulkDP.order B).Perm (List.range' 2 (B+3)) := List.mergeSort_perm _ _
  obtain ⟨i,h,l⟩ := List.mem_range'.mp (p.mem_iff.mp g)
  unfold boundary
  split
  · exact Nat.size_pos.mpr (by omega)
  have a := length_prod (word_valid t)
  rw [word_prod (by omega)] at a
  by_contra! w
  have u := (Nat.size_le.mp w).trans_le a
  omega

def state (n : ℕ) (J L : List ℕ) :=
  (n-L.sum,trim (n-L.sum) J (vector J L))

theorem state_card (n : ℕ) (A : Finset (List ℕ)) (J : List ℕ) :
    (A.image (state n J)).card ≤ (n+1)*(A.image (vector J)).card := by
  let S := (range (n+1)) ×ˢ (A.image (vector J))
  let f := fun p : ℕ × List ℕ => (p.1,trim p.1 J p.2)
  have e : A.image (state n J) ⊆ S.image f := by
    intro x hx
    obtain ⟨L,hL,rfl⟩ := mem_image.mp hx
    exact mem_image.mpr ⟨(n-L.sum,vector J L),
      mem_product.mpr ⟨mem_range.mpr (by omega),mem_image_of_mem _ hL⟩,rfl⟩
  apply (card_le_card e).trans
  apply card_image_le.trans
  rw [card_product,card_range]

theorem states_bound {n B t : ℕ} {P Q : List ℕ} (X : ℕ) (A : Finset (List ℕ))
    (e : BulkDP.order B = P ++ t::Q)
    (s : ∀ L ∈ A, L.sum ≤ n) (a : ∀ L ∈ A, ∀ i ∈ L, i ∈ P) :
    (A.image (state n ((t::Q) ++ [1]))).card ≤
      (n+2)^(n/(X+1)) * (n+1)^(2*(bins X).card*(B+4).size+5) := by
  apply (state_card _ _ _).trans
  apply (Nat.mul_le_mul_left _ (schedule_width X A e s a)).trans
  have h := Nat.pow_le_pow_right (show 0 < n+1 by omega)
    (Nat.mul_le_mul_left (2*(bins X).card) (boundary_size e))
  apply (Nat.mul_le_mul_left (n+1) (Nat.mul_le_mul_right ((n+1)^4)
    (Nat.mul_le_mul_left ((n+2)^(n/(X+1))) h))).trans
  rw [pow_add]
  exact le_of_eq (by ring)

end GraphCounts.BitLayer.OnePass.Cut
