import GraphCounts.PrimeBand

/-! Pair two equally weighted label sequences, reflecting the second.
All resulting assignments have exactly the same total bit budget. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset

abbrev Tags (k m : ℕ) := Fin k → Fin (m+1)
abbrev Slots (k : ℕ) := Fin k ⊕ Fin k

variable {k m : ℕ}

def score (a : Tags k m) := ∑ i, (a i).val

theorem score_bound (a : Tags k m) : score a ≤ k*m := by
  apply (sum_le_card_nsmul _ _ m (fun i _ => Nat.le_of_lt_succ (a i).isLt)).trans
  simp

theorem balanced (k m : ℕ) :
    ∃ A : Finset (Tags k m), (m+1)^k ≤ A.card*(k*m+1) ∧
      ∀ a ∈ A, ∀ b ∈ A, score a = score b := by
  let F := fun j => (univ : Finset (Tags k m)).filter fun a => score a = j
  obtain ⟨j,_,top⟩ := exists_max_image (range (k*m+1)) (fun i => (F i).card)
    ⟨0,mem_range.mpr (by omega)⟩
  refine ⟨F j,?_,fun _ a _ b => (mem_filter.mp a).2.trans (mem_filter.mp b).2.symm⟩
  have h := card_le_mul_card_image_of_maps_to (f := @score k m)
    (s := univ) (t := range (k*m+1))
    (fun a _ => mem_range.mpr (Nat.lt_succ_of_le (score_bound a))) (F j).card top
  simpa only [card_univ,Tags,Fintype.card_fun,Fintype.card_fin,card_range] using h

def label (z : Tags k m × Tags k m) : Slots k → ℕ :=
  Sum.elim (fun i => (z.1 i).val) (fun i => m-(z.2 i).val)

theorem label_le (z : Tags k m × Tags k m) (i : Slots k) : label z i ≤ m := by
  cases i with
  | inl j => exact Nat.le_of_lt_succ (z.1 j).isLt
  | inr j => exact Nat.sub_le _ _

theorem label_sum {z : Tags k m × Tags k m} (e : score z.1 = score z.2) :
    ∑ i, label z i = k*m := by
  rw [Fintype.sum_sum_type]
  simp only [label,Sum.elim_inl,Sum.elim_inr]
  rw [sum_tsub_distrib _ (fun i _ => Nat.le_of_lt_succ (z.2 i).isLt),sum_const,
    card_univ,Fintype.card_fin,smul_eq_mul]
  change score z.1 + (k*m - score z.2) = k*m
  rw [e,Nat.add_sub_of_le (score_bound z.2)]

theorem label_inj {z w : Tags k m × Tags k m} (h : ∀ i, label z i = label w i) : z = w := by
  apply Prod.ext
  · funext i
    exact Fin.ext (h (.inl i))
  · funext i
    apply Fin.ext
    have u : m-(z.2 i).val = m-(w.2 i).val := h (.inr i)
    omega

def block (B L : ℕ) (z : Tags k m × Tags k m) : Finset (Slots k → ℕ) :=
  Fintype.piFinset fun i => band (B + label z i * L) L

def floorBits (k m B L : ℕ) := 2*k*B+k*m*L

theorem bits_sum (B L : ℕ) {z : Tags k m × Tags k m} (e : score z.1 = score z.2) :
    (∑ i, (B+label z i*L)) = floorBits k m B L := by
  rw [sum_add_distrib,← sum_mul,label_sum e,sum_const,card_univ,Fintype.card_sum,
    Fintype.card_fin,smul_eq_mul,floorBits,two_mul]

theorem block_size {B L : ℕ} (a : 3 ≤ B+L) (v : 4*(B+m*L+L) ≤ 2^L)
    {z : Tags k m × Tags k m} (e : score z.1 = score z.2) :
    2^floorBits k m B L ≤ (block B L z).card := by
  rw [block,Fintype.card_piFinset,← bits_sum B L e,← prod_pow_eq_pow_sum]
  apply prod_le_prod'
  intro i _
  have h := Nat.mul_le_mul_right L (label_le z i)
  exact band_size _ _ (by omega) (by omega)

theorem block_disjoint (B L : ℕ) {z w : Tags k m × Tags k m} (h : z ≠ w) :
    Disjoint (block B L z) (block B L w) := by
  rw [Finset.disjoint_left]
  intro f a b
  exact h (label_inj fun i => band_unique (Fintype.mem_piFinset.mp a i)
    (Fintype.mem_piFinset.mp b i))

end GraphCounts.BitLayer.OnePass.Cut
