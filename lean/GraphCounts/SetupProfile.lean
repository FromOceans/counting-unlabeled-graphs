import GraphCounts.BandCheck

/-! Aggregate precomputation and histogram-test charges on unary inputs.
This includes a full band search per coordinate and one setup per target. -/
namespace GraphCounts.UnaryVerifier
open Arithmetic Decode Decode.Row Mark.Joint Finset
open Tableau.Tape.GridClause.Layout.Joint.Source.Certificate
variable {A Q : Type} [Fintype A] [Fintype Q] (V : UnaryVerifier A Q)

noncomputable def preparation (n : ℕ) :=
  bandsFee 6 (V.steps n+1) + ∑ b : V.Targets n, setupFee (sizes b.val)

theorem preparation_poly : FeeBound id V.preparation := by
  obtain ⟨P,hP,p⟩ := setup_bound V.groups
  obtain ⟨Q,hQ,q⟩ := bands_poly 6
  have a := hQ.comp (V.steps_poly.add (.const 1))
  refine ⟨_,a.add (V.candidates_poly.mul (hP.comp V.mergeCap_poly)),?_⟩
  intro n
  apply Nat.add_le_add (q (V.steps n+1))
  have each (b : V.Targets n) (_ : b ∈ univ) : setupFee (sizes b.val) ≤ P (V.mergeCap n) := by
    have hm : V.groupCap n ≤ V.mergeCap n := Nat.le_add_right _ _
    exact p ⟨sizes b.val,V.mergeCap n,
      fun i => (Nat.le_of_lt_succ (b.val.val.1 i).isLt).trans hm,
      (Nat.le_add_left _ _).trans (V.pool_le_cap n b)⟩
  apply (sum_le_sum each).trans
  rw [sum_const,card_univ,smul_eq_mul]
  exact Nat.mul_le_mul_right _ (terms_le V.codec n (V.length n) V.start V.accept V.rule V.steps)

noncomputable def setupCharge (n : ℕ) :=
  V.preparation n + V.histogramTests n + V.listCharge n

theorem setup_poly : FeeBound id V.setupCharge := by
  obtain ⟨P,hP,p⟩ := V.preparation_poly
  obtain ⟨Q,hQ,q⟩ := V.histogram_tests_poly
  exact ⟨_,(hP.add hQ).add V.list_poly,fun n => Nat.add_le_add
    (Nat.add_le_add (p n) (q n)) (V.list_le n)⟩

theorem setup_profile :
    ∃ (D : FiniteDecoder) (P : ℕ → ℕ), D.width.eval = V.queries ∧ NatPolynomial P ∧
      ∀ n, Stack.execute (D.emit n) (D.feed a n) = (V.witnesses n).bits ∧
        V.setupCharge n + (D.emit n).length + (D.program n).work (D.feed a n) ≤ P n := by
  obtain ⟨D,P,hD,hP,g⟩ := V.binary_profile
  obtain ⟨Q,hQ,q⟩ := V.setup_poly
  refine ⟨D,_,hD,(hQ.add hP).add hP,?_⟩
  intro n
  obtain ⟨e,h,w⟩ := g n
  exact ⟨e,Nat.add_le_add (Nat.add_le_add (q n) (h.trans w)) w⟩

end GraphCounts.UnaryVerifier
