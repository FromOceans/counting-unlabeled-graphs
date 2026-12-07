import GraphCounts.Dilation
import Mathlib.GroupTheory.Perm.Centralizer

namespace GraphCounts.Decode
open Finset

theorem z_product (L : List ℕ) :
    z L = L.prod * ∏ i ∈ L.toFinset, (L.count i).factorial := by
  induction L with
  | nil => simp [z]
  | cons x L ih =>
    have h : (∏ i ∈ (x::L).toFinset, ((x::L).count i).factorial) =
        (L.count x + 1) * ∏ i ∈ L.toFinset, (L.count i).factorial := by
      rw [List.toFinset_cons,← mul_prod_erase _ _ (mem_insert_self x L.toFinset),
        List.count_cons_self,Nat.factorial_succ,erase_insert_eq_erase]
      have he : (∏ i ∈ L.toFinset.erase x, ((x::L).count i).factorial) =
          ∏ i ∈ L.toFinset.erase x, (L.count i).factorial := by
        apply prod_congr rfl
        intro i hi
        rw [List.count_cons_of_ne (mem_erase.mp hi).1.symm]
      rw [he,mul_assoc]
      by_cases hx : x ∈ L.toFinset
      · rw [mul_prod_erase _ (fun i => (L.count i).factorial) hx]
      · have hz := List.count_eq_zero_of_not_mem (show x ∉ L by simpa using hx)
        rw [hz,erase_eq_of_notMem hx,Nat.factorial_zero,one_mul]
    rw [z,ih,h,List.prod_cons]
    ring

theorem z_restore (d r : ℕ) (L : List ℕ) (h : d ∉ L) :
    z (List.replicate r d ++ L) = d^r * r.factorial * z L := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [List.replicate_succ,List.cons_append,z,ih,List.count_append,List.count_replicate,
      List.count_eq_zero_of_not_mem h,Nat.factorial_succ,pow_succ]
    simp only [beq_self_eq_true,if_true,add_zero]
    ring

/-- Mathlib's cycleType omits fixed points. Inserting f ones recovers the
full cycle list used by the marked and dilation arguments. -/
theorem class_size (n : ℕ) (L : List ℕ) (hs : L.sum ≤ n) (hl : ∀ x ∈ L, 2 ≤ x) :
    ((univ : Finset (PermN n)).filter (fun p => p.cycleType = (L : Multiset ℕ))).card *
      z (List.replicate (n-L.sum) 1 ++ L) = n.factorial := by
  have hn : 1 ∉ L := fun h => by have := hl 1 h; omega
  rw [z_restore 1 _ L hn,one_pow,one_mul,z_product,← mul_assoc (n-L.sum).factorial]
  have he := Equiv.Perm.card_of_cycleType_mul_eq (Fin n) (L : Multiset ℕ)
  rw [if_pos (by simpa using And.intro hs hl : (L : Multiset ℕ).sum ≤ Fintype.card (Fin n) ∧ ∀ a ∈ (L : Multiset ℕ), 2 ≤ a)] at he
  simpa using he

end GraphCounts.Decode
