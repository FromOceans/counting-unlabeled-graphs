import GraphCounts.PrimePhiRatio
import GraphCounts.PrimeSandwich
import Mathlib.NumberTheory.Bertrand

/-! Encode a vector by a multiset. Moving the threshold to a nearby
prime lets us reuse the principal term from the exact algorithm. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset Decode
open scoped Classical
noncomputable section


variable {S p m : ℕ}

def vectorBag (z : Point S) : Histogram :=
  ∑ i, Multiset.replicate (z i) (i.val+1)

theorem vector_read (z : Point S) (j : Fin S) :
    (vectorBag z).count (j.val+1) = z j := by
  unfold vectorBag
  change Multiset.count _ (Multiset.map _ (univ : Finset (Fin S)).val).sum = _
  rw [Multiset.count_sum]
  change ∑ i, Multiset.count (j.val+1) (Multiset.replicate (z i) (i.val+1)) = z j
  simp [Multiset.count_replicate,Fin.val_inj]

theorem vector_budget (z : Point S) :
    (vectorBag z).sum ≤ (S.size+1)*phiCharge z := by
  rw [vectorBag,Multiset.sum_sum,phiCharge,mul_sum]
  apply sum_le_sum
  intro i _
  simpa [mul_assoc,mul_comm,mul_left_comm] using
    Nat.mul_le_mul_right (z i) (length_totient (Nat.succ_pos _) i.isLt)

theorem vector_smooth {z : Point S} (a : 0 < p) (b : p*phiCharge z ≤ m)
    (h : ∀ i, 0 < z i → (word (i.val+1)).headD 0 < p) :
    vectorBag z ∈ smoothBags ((S.size+1)*m) p p := by
  apply (smooth_mem a).mpr
  constructor
  · apply (Nat.mul_le_mul_left p (vector_budget z)).trans
    rw [mul_left_comm]
    exact Nat.mul_le_mul_left _ b
  · intro x w
    obtain ⟨i,_,y⟩ := Multiset.mem_sum.mp w
    obtain ⟨c,rfl⟩ := Multiset.mem_replicate.mp y
    exact ⟨Nat.succ_pos _,h i (by omega)⟩

theorem bag_to_principal (a : 0 < p) :
    (smoothBags m p p).card ≤ principal (8*m) := by
  by_cases k : m < p
  · apply le_trans _ (principal_pos (8*m))
    apply card_le_one.mpr
    have z (R : Histogram) (w : R ∈ smoothBags m p p) : R = 0 := by
      obtain ⟨b,c⟩ := (smooth_mem a).mp w
      by_contra v
      obtain ⟨i,y⟩ := Multiset.exists_mem_of_ne_zero v
      have l := (c i y).1.trans_le (Multiset.le_sum_of_mem y)
      exact (not_le_of_gt k) ((Nat.le_mul_of_pos_right p l).trans b)
    exact fun R w T u => (z R w).trans (z T u).symm
  obtain ⟨q,g,v,y⟩ := Nat.exists_prime_lt_and_le_two_mul (max p 4) (by omega)
  have f : q ∈ candidates (8*m) :=
    mem_filter.mpr ⟨mem_range.mpr (by omega),g,by omega⟩
  apply le_trans _ (le_sup (f := fun j => (smoothBags (8*m) j j).card) f)
  apply card_le_card
  intro R w
  obtain ⟨b,c⟩ := (smooth_mem a).mp w
  refine (smooth_mem g.pos).mpr ⟨?_,fun i hi =>
    ⟨(c i hi).1,(c i hi).2.trans_le (by omega)⟩⟩
  exact (Nat.mul_le_mul_right _ (show q ≤ 8*p by omega)).trans
    (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ b)

end
end GraphCounts.BitLayer.OnePass.Cut
