import GraphCounts.DigitBounds

/-! Bound the full dividend before the two cancellations in tuple recovery. -/
namespace GraphCounts.Decode
open Finset Mark Mark.Joint
variable {k r t : ℕ}

theorem product_bound {ι : Type} (s : Finset ι) (f : ι → ℕ) {B : ℕ}
    (h : ∀ i ∈ s, f i ≤ 2^B) : ∏ i ∈ s, f i ≤ 2^(B*s.card) := by
  apply (prod_le_prod (fun _ _ => Nat.zero_le _) h).trans
  rw [prod_const,pow_mul]

theorem normalization_bound (p : ℕ → ℕ) (n c : Fin k → ℕ)
    (hn : ∀ i, n i ≤ r) (hc : ∀ i, c i ≤ r) (hp : ∀ i : Fin k, groupScale p i ≤ r) :
    normalization p n c (indices k) ≤ 2^((r*r+r*r)*k) := by
  unfold normalization indices
  rw [← List.prod_toFinset _ (List.nodup_finRange k)]
  have e : (List.finRange k).toFinset = univ := by ext; simp
  rw [e]
  exact (product_bound _ _ (fun i _ => mul_bits (fact_bits (hn i))
    (pow_bits ((hp i).trans Nat.lt_two_pow_self.le) (hc i)))).trans (by simp)

variable (n : Fin k → ℕ) (u : Target k)

theorem merged_bound (v : ↥(tupleQueries n) → ℕ) (hv : ∀ i, v i = a i.val) :
    u.countMerged (tagsFor n) (indices k) (planSize n) (marks n) v ≤ (planSize n).factorial := by
  have h : (marks n).Nodup := List.nodup_dedup _
  obtain ⟨ht,hb⟩ := concrete_radix (planSize n)
  unfold Target.countMerged
  rw [readAll_correct ht hb h (by simp [marks,planMarks]) (by simp [marks,planMarks]) _ v hv]
  apply (card_le_univ _).trans
  simp [PermN,Fintype.card_perm]

theorem vertex_bound (hn : ∀ i, n i ≤ r) : vertexFactor n ≤ 2^(r*r*k) := by
  exact (product_bound univ _ (fun i _ => fact_bits (hn i))).trans (by simp)

theorem tuples_bound (v : ↥(tupleQueries n) → ℕ) (hv : ∀ i, v i = a i.val) :
    u.recoverTuples n v ≤ vertexFactor n := by
  rw [Target.recoverTuples_correct n u v hv]
  apply (card_le_univ _).trans
  simp [TuplePerm,Fintype.card_pi,PermN,Fintype.card_perm,vertexFactor]

theorem merge_dividend (v : ↥(tupleQueries n) → ℕ) (hv : ∀ i, v i = a i.val)
    (hn : ∀ i, n i ≤ r) (hc : ∀ i, u.cycles i ≤ r)
    (hp : ∀ i : Fin k, groupScale (tagsFor n) i ≤ r) (hm : planSize n ≤ r) :
    u.countMerged (tagsFor n) (indices k) (planSize n) (marks n) v *
      normalization (tagsFor n) n u.cycles (indices k) ≤ 2^(r*r+(r*r+r*r)*k) :=
  mul_bits ((merged_bound n u v hv).trans (fact_bits hm))
    (normalization_bound _ _ _ hn hc hp)

namespace Row.Tables
variable {m K c : ℕ} [NeZero m] (T : Tables c t K)

theorem factor_le (s : Finset ℕ) (hs : s.val.sum ≤ r) : ∏ x ∈ s, x ≤ 2^r := by
  rw [sum_val] at hs
  apply (prod_le_prod (fun _ _ => Nat.zero_le _) (fun x _ => Nat.lt_two_pow_self.le)).trans
  rw [Finset.prod_pow_eq_pow_sum]
  exact Nat.pow_le_pow_right (by decide) hs

theorem aux_le (i : Fin (c+(K+K))) :
    z (lists (T.layout m).aux i) ≤ 2^(groupBudget m K) := by
  let a := initialPrimes (cutoff m c K i)
  have nd : (lists (T.layout m).aux i).Nodup := by
    rw [← Multiset.coe_nodup,lists,Multiset.coe_toList]
    exact a.nodup
  rw [z_nodup nd,lists,Multiset.prod_toList]
  change a.val.prod ≤ _
  have h : a.val.sum ≤ groupBudget m K :=
    (prefix_le (cutoff_le m i)).trans (Nat.le_add_right _ _)
  simpa only [Finset.prod_val] using factor_le a h

theorem correction_bound :
    (∏ j, (T.layout m).correction j) ≤ 2^(groupBudget m K * (c+(K+K)+1) * (t+1)) := by
  rw [Layout.correction_eq]
  have h (j : Option (Fin t)) (_ : j ∈ univ) :
      (T.layout m).weight j ≤ 2^(groupBudget m K * (c+(K+K)+1)) := by
    cases j with
    | none =>
      apply (product_bound _ _ (fun i _ => T.aux_le (m := m) i)).trans
      exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _
        ((card_le_univ _).trans (by simp)))
    | some j =>
      have e : (T.layout m).weight (some j) ≤ 2^(groupBudget m K) :=
        factor_le _ ((T.rows_le j).trans (Nat.le_add_left _ _))
      exact e.trans (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_right _ (by omega)))
  exact (product_bound univ _ h).trans (by simp)

end Row.Tables
end GraphCounts.Decode

namespace GraphCounts.Decode.Row.Tables
open Finset Mark Mark.Joint
variable {m K c t : ℕ} [NeZero m] (T : Tables c t K)

def cancelBits (k t r : ℕ) := r*r*k + r*(k+1)*(t+1) + 1

theorem cancel_poly (k t : ℕ) : NatPolynomial (cancelBits k t) := by
  have v := NatPolynomial.var
  exact (((v.mul v).mul (.const k)).add ((v.mul (.const (k+1))).mul (.const (t+1)))).add (.const 1)

theorem family_dividend (b : Box (c+(K+K)) (groupBudget m K))
    (v : ↥(tupleQueries (sizes b)) → ℕ) (hv : ∀ i, v i = a i.val) :
    ((target b).recoverTuples (sizes b) v * (∏ j, (T.layout m).correction j)).size ≤
      cancelBits (c+(K+K)) t (groupBudget m K) := by
  have hn (i) : sizes b i ≤ groupBudget m K := Nat.le_of_lt_succ (b.val.1 i).isLt
  have h := (tuples_bound (sizes b) (target b) v hv).trans (vertex_bound _ hn)
  apply Nat.size_le.mpr
  apply lt_of_le_of_lt (mul_bits h (T.correction_bound (m := m)))
  exact Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self _)

end GraphCounts.Decode.Row.Tables
