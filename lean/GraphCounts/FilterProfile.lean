import GraphCounts.CellCheck

/-! Sum the predicate charges over all raw histogram cells for every
retained target. No early rejection is assumed. -/
namespace GraphCounts.Arithmetic
open Decode Mark.Joint Finset

def filterFee {k : ℕ} (n : Fin k → ℕ) (u : Target k) :=
  ∑ j : Cycles n, ∑ i : HistogramIndex n, (cellCheck n u j i).fee

theorem filter_budget (k : ℕ) :
    ∃ P, NatPolynomial P ∧ ∀ (n : Fin k → ℕ) (u : Target k) (r : ℕ),
      poolSize k (totalSize n) ≤ r →
      (∀ a, u.cycles a ≤ r) → (∀ a, u.fixed a ≤ r) → (∀ a b, u.matrix a b ≤ r*r) →
      filterFee n u ≤ P r := by
  obtain ⟨P,hP,g⟩ := cell_check_budget k
  refine ⟨_,(NatPolynomial.var.add (.const 1)).mul ((cell_poly (2*k+2)).mul hP),?_⟩
  intro n u r hr hc hf hm
  have hn : planSize n ≤ r := (planSize_le n).trans ((Nat.le_add_right _ _).trans hr)
  have bound := g n u r hr hc hf hm
  have card : Fintype.card (HistogramIndex n) ≤ cellBound (2*k+2) r :=
    index_card hn (planMarks_length _ _) (fun x hx =>
      (planMarks_le n x hx).trans ((Nat.le_add_left _ _).trans hr))
  have each (j : Cycles n) (_ : j ∈ univ) :
      (∑ i : HistogramIndex n, (cellCheck n u j i).fee) ≤ cellBound (2*k+2) r * P r := by
    apply (sum_le_sum (fun i _ => bound j i)).trans
    rw [sum_const,card_univ,smul_eq_mul]
    exact Nat.mul_le_mul_right _ card
  apply (sum_le_sum each).trans
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  exact Nat.mul_le_mul_right _ (Nat.add_le_add_right hn 1)

end GraphCounts.Arithmetic

namespace GraphCounts.UnaryVerifier
open Arithmetic Decode Decode.Row Mark.Joint Finset
open Tableau.Tape.GridClause.Layout.Joint.Source.Certificate
variable {A Q : Type} [Fintype A] [Fintype Q] (V : UnaryVerifier A Q)

noncomputable def histogramTests (n : ℕ) :=
  ∑ b : V.Targets n, filterFee (sizes b.val) (target b.val)

theorem histogram_tests_poly :
    ∃ P, NatPolynomial P ∧ ∀ n, V.histogramTests n ≤ P n := by
  obtain ⟨P,hP,g⟩ := filter_budget V.groups
  refine ⟨_,V.candidates_poly.mul (hP.comp V.mergeCap_poly),?_⟩
  intro n
  have r : V.groupCap n ≤ V.mergeCap n := Nat.le_add_right _ _
  have each (b : V.Targets n) (_ : b ∈ univ) :
      filterFee (sizes b.val) (target b.val) ≤ P (V.mergeCap n) :=
    g _ _ _ (V.pool_le_cap n b)
      (fun i => (Nat.le_of_lt_succ (b.val.val.2.1 i).isLt).trans r)
      (fun i => (Nat.le_of_lt_succ (b.val.val.2.2.1 i).isLt).trans r)
      (fun i j => (Nat.le_of_lt_succ (b.val.val.2.2.2 i j).isLt).trans (Nat.mul_le_mul r r))
  apply (sum_le_sum each).trans
  rw [sum_const,card_univ,smul_eq_mul]
  exact Nat.mul_le_mul_right _ (terms_le V.codec n (V.length n) V.start V.accept V.rule V.steps)

end GraphCounts.UnaryVerifier
