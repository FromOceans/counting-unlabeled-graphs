import GraphCounts.NormalizeBounds

/-! Apply the normalization estimates to every verifier target. All partial
sums are bounded by the complete count since no term is negative. -/
namespace GraphCounts.UnaryVerifier
open Decode Decode.Row Decode.Row.Tables Finset Mark.Joint
open Tableau.Tape.GridClause.Layout.Joint.Source.Certificate
variable {A Q : Type} [Fintype A] [Fintype Q] (V : UnaryVerifier A Q)

noncomputable def groupCap (n : ℕ) := groupBudget (V.steps n+1) 6
noncomputable def mergeCap (n : ℕ) :=
  V.groupCap n + poolSize V.groups (V.groups * V.groupCap n)
noncomputable def mergeBits (n : ℕ) :=
  let r := V.mergeCap n
  r*r + (r*r+r*r)*V.groups + 1

omit [Fintype A] [Fintype Q] in
theorem groupCap_poly : NatPolynomial V.groupCap :=
  (Tables.budget_poly 6).comp (V.steps_poly.add (.const 1))

theorem mergeCap_poly : NatPolynomial V.mergeCap :=
  V.groupCap_poly.add ((planSize_poly _).comp ((NatPolynomial.const V.groups).mul V.groupCap_poly))

theorem mergeBits_poly : NatPolynomial V.mergeBits := by
  have a := V.mergeCap_poly.mul V.mergeCap_poly
  exact (a.add ((a.add a).mul (.const V.groups))).add (.const 1)

theorem pool_le_cap (n : ℕ) (b : V.Targets n) :
    poolSize V.groups (totalSize (sizes b.val)) ≤ V.mergeCap n :=
  (poly_mono (planSize_poly V.groups) (Layout.box_size b.val)).trans (Nat.le_add_left _ _)

theorem merged_bits (n : ℕ) (b : V.Targets n) (v : ↥(tupleQueries (sizes b.val)) → ℕ)
    (hv : ∀ i, v i = a i.val) :
    let s := sizes b.val
    let u := target b.val
    (u.countMerged (tagsFor s) (indices V.groups) (planSize s) (marks s) v *
      normalization (tagsFor s) s u.cycles (indices V.groups)).size ≤ V.mergeBits n := by
  intro s u
  have g : V.groupCap n ≤ V.mergeCap n := Nat.le_add_right _ _
  have hn (i) : s i ≤ V.mergeCap n := (Nat.le_of_lt_succ (b.val.val.1 i).isLt).trans g
  have hc (i) : u.cycles i ≤ V.mergeCap n := (Nat.le_of_lt_succ (b.val.val.2.1 i).isLt).trans g
  have hp (i : Fin V.groups) : groupScale (tagsFor s) i ≤ V.mergeCap n :=
    (groupScale_le s i).trans ((Nat.le_add_left _ _).trans (V.pool_le_cap n b))
  have hm : planSize s ≤ V.mergeCap n :=
    (planSize_le s).trans ((Nat.le_add_right _ _).trans (V.pool_le_cap n b))
  apply Nat.size_le.mpr
  exact lt_of_le_of_lt (merge_dividend s u v hv hn hc hp hm)
    (Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self _))

noncomputable def factor (n : ℕ) :=
  ∏ j, ((machine V.start V.accept V.rule).layout (V.steps n+1)).correction j

noncomputable def familyBits (n : ℕ) :=
  cancelBits V.groups (Fintype.card (Name A Q)) (V.groupCap n)

theorem familyBits_poly : NatPolynomial V.familyBits :=
  (cancel_poly _ _).comp V.groupCap_poly

theorem family_bits (n : ℕ) (b : V.Targets n) (v : ↥(tupleQueries (sizes b.val)) → ℕ)
    (hv : ∀ i, v i = a i.val) :
    ((target b.val).recoverTuples (sizes b.val) v * V.factor n).size ≤ V.familyBits n :=
  (machine V.start V.accept V.rule).family_dividend b.val v hv

noncomputable def finalBits (n : ℕ) :=
  ((V.steps n+1)*(V.steps n+1))*6 + V.length n + 1

omit [Fintype A] [Fintype Q] in
theorem finalBits_poly : NatPolynomial V.finalBits := by
  have m := V.steps_poly.add (.const 1)
  exact (((m.mul m).mul (.const 6)).add V.length_poly).add (.const 1)

noncomputable def subtotal (n : ℕ) (S : Finset (V.Targets n)) :=
  ∑ b ∈ S, (target b.val).recoverFamilies (sizes b.val) (V.factor n) (fun i => a i.val)

theorem subtotal_eq (n : ℕ) :
    V.subtotal n univ = (V.steps n+1).factorial^6 * V.witnesses n := by
  rw [V.bounded_count]
  exact count_certificates V.codec n (V.length n) V.start V.accept V.rule (V.steps n)
    (by unfold steps; omega) (by unfold steps; omega) (fun i => a i.val) (fun _ => rfl)

theorem subtotal_bits (n : ℕ) (S : Finset (V.Targets n)) :
    (V.subtotal n S).size ≤ V.finalBits n := by
  have h : V.subtotal n S ≤ V.subtotal n univ := sum_le_sum_of_subset (subset_univ _)
  rw [V.subtotal_eq] at h
  have e := Nat.pow_le_pow_left (Mark.fact_bits (le_refl (V.steps n+1))) 6
  rw [← pow_mul] at e
  apply Nat.size_le.mpr
  exact lt_of_le_of_lt (h.trans (Mark.mul_bits e (V.witnesses_le n)))
    (Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self _))

end GraphCounts.UnaryVerifier
