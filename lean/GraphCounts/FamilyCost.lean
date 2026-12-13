import GraphCounts.NormalizeCost

/-! Specialize the numerical kernels to all retained verifier targets. -/
namespace GraphCounts.UnaryVerifier
open Arithmetic Decode Decode.Row Decode.Row.Tables Finset Mark.Joint
open Tableau.Tape.GridClause.Layout.Joint.Source.Certificate
variable {A Q : Type} [Fintype A] [Fintype Q] (V : UnaryVerifier A Q)

theorem accurate_lookup (n : ℕ) (v : Fin (V.queries n) → ℕ) (hv : ∀ i, v i = a i.val)
    (b : V.Targets n) : Accurate (lookup v) (sizes b.val) := by
  intro q hq
  have h : q < V.queries n := mem_range.mp
    (query_subset V.codec n (V.length n) V.start V.accept V.rule (V.steps n)
      (mem_biUnion.mpr ⟨b,mem_univ _,hq⟩))
  rw [lookup,dif_pos h]
  exact hv _

noncomputable def normalRadius (n : ℕ) :=
  V.mergeCap n + V.groupCap n * (V.groups+1) * (Fintype.card (Name A Q)+1)

theorem normal_poly : NatPolynomial V.normalRadius :=
  V.mergeCap_poly.add ((V.groupCap_poly.mul (.const _)).mul (.const _))

theorem factor_limit (n : ℕ) : V.factor n ≤ 2^V.normalRadius n :=
  ((machine V.start V.accept V.rule).correction_bound (m := V.steps n+1)).trans
    (Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _))

noncomputable def perTarget (n : ℕ) (v : Fin (V.queries n) → ℕ) (b : V.Targets n) :=
  familyRun (lookup v) (sizes b.val) (target b.val) (V.factor n)

theorem target_budget :
    ∃ P, NatPolynomial P ∧ ∀ n (v : Fin (V.queries n) → ℕ), (∀ i, v i = a i.val) →
      ∀ b, (V.perTarget n v b).2 ≤ P n := by
  obtain ⟨P,hP,g⟩ := merge_budget V.groups
  obtain ⟨Q,hQ,q⟩ := normalize_control V.groups
  have t := (NatPolynomial.const V.groups).mul V.groupCap_poly
  refine ⟨_,(hP.comp t).add (hQ.comp V.normal_poly),?_⟩
  intro n v hv b
  let s := sizes b.val
  let u := target b.val
  have h := V.accurate_lookup n v hv b
  have hr : V.mergeCap n ≤ V.normalRadius n := Nat.le_add_right _ _
  have a : V.groupCap n ≤ V.normalRadius n := (Nat.le_add_right _ _).trans hr
  have z := (V.pool_le_cap n b).trans hr
  have hn (i) : s i ≤ V.normalRadius n := (Nat.le_of_lt_succ (b.val.val.1 i).isLt).trans a
  have hc (i) : u.cycles i ≤ V.normalRadius n := (Nat.le_of_lt_succ (b.val.val.2.1 i).isLt).trans a
  have hp (i : Fin V.groups) : groupScale (tagsFor s) i ≤ V.normalRadius n :=
    (groupScale_le s i).trans ((Nat.le_add_left _ _).trans z)
  have hm : planSize s ≤ V.normalRadius n :=
    (planSize_le s).trans ((Nat.le_add_right _ _).trans z)
  exact Nat.add_le_add ((g _ _ h u).trans (poly_mono hP (Layout.box_size b.val)))
    (q ⟨V.normalRadius n,s,u.cycles,_,planSize s,_,V.factor n,hn,hc,hp,hm,
      (merge_le _ _ u h).trans (Mark.fact_bits hm),V.factor_limit n⟩).2

noncomputable def sumRun (n : ℕ) (v : Fin (V.queries n) → ℕ) :=
  gather univ (V.perTarget n v)

theorem sum_out (n : ℕ) (v : Fin (V.queries n) → ℕ) (hv : ∀ i, v i = a i.val) :
    (V.sumRun n v).1 = V.subtotal n univ := by
  simp only [sumRun,gather_val,perTarget,family_out,directFamilies_eq,subtotal]
  apply sum_congr rfl
  intro b _
  apply congrArg ((target b.val).recoverFamilies (sizes b.val) (V.factor n))
  funext i
  exact V.accurate_lookup n v hv b i.val i.property

theorem sum_budget :
    ∃ P, NatPolynomial P ∧ ∀ n (v : Fin (V.queries n) → ℕ), (∀ i, v i = a i.val) →
      (V.sumRun n v).2 ≤ P n := by
  obtain ⟨P,hP,g⟩ := V.target_budget
  refine ⟨_,(V.candidates_poly.mul hP).add
    (V.candidates_poly.mul (Arithmetic.charge_poly.comp V.finalBits_poly)),?_⟩
  intro n v hv
  have h : (V.sumRun n v).1 ≤ 2^V.finalBits n := by
    rw [V.sum_out n v hv]
    exact (Nat.size_le.mp (V.subtotal_bits n univ)).le
  have hc : Fintype.card (V.Targets n) ≤ V.candidates n :=
    terms_le V.codec n (V.length n) V.start V.accept V.rule V.steps
  apply (gather_cost _ _ h).trans
  rw [card_univ]
  apply Nat.add_le_add _ (Nat.mul_le_mul_right _ hc)
  apply (sum_le_sum (fun b _ => g n v hv b)).trans
  rw [sum_const,card_univ,smul_eq_mul]
  exact Nat.mul_le_mul_right _ hc

end GraphCounts.UnaryVerifier
