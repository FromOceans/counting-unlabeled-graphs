import GraphCounts.DirectOracle

/-! Work of the selected calls of the direct verifier decoder. The aggregate
counter covers the measured joint solver, prime trial divisions, the raw
target count and the lengths of the query and answer vectors. -/
namespace GraphCounts.Decode
open Finset Mark.Joint
variable {k : ℕ} (o : ℕ → ℕ) (n : Fin k → ℕ) (u : Target k)

def selectedCharge :=
  let N := planSize n
  let t := stretchFactor N
  ∑ j : Fin (N+1),
    let s := u.select (tagsFor n) (indices k) (full (marks n) N j.val)
    ∑ i ∈ s.cells, (measured o (dilate t (marks n)) (t*N) j.val
      (multAt t (s.mult i)) (sumAt t (s.gcdSum i))).2

theorem selected_le : selectedCharge o n u ≤ pool o (marks n) (planSize n) := by
  unfold selectedCharge pool
  apply sum_le_sum
  intro j _
  let s := u.select (tagsFor n) (indices k) (full (marks n) (planSize n) j.val)
  exact sum_le_sum_of_subset (f := charge o (marks n) (planSize n) j) (subset_univ s.cells)

end GraphCounts.Decode

namespace GraphCounts.UnaryVerifier
open Finset Decode Decode.Row Mark.Joint
variable {A Q : Type} [Fintype A] [Fintype Q] (V : UnaryVerifier A Q)

noncomputable def selected (n : ℕ) (v : Fin (V.queries n) → ℕ) :=
  ∑ b : V.Targets n, selectedCharge (lookup v) (sizes b.val) (target b.val)

theorem selected_bound (n : ℕ) (v : Fin (V.queries n) → ℕ) :
    V.selected n v ≤ V.chargeBound n := by
  apply le_trans _ (V.jointCharge_le n (lookup v))
  exact sum_le_sum fun b _ => selected_le _ _ _

noncomputable def resources (n : ℕ) :=
  V.queries n + V.answerBits n + V.candidates n + V.trialBudget n + V.chargeBound n

theorem resources_poly : NatPolynomial V.resources :=
  (((V.queries_poly.add V.answerBits_poly).add V.candidates_poly).add V.trial_poly).add V.charge_poly

noncomputable def used (n : ℕ) (v : Fin (V.queries n) → ℕ) :=
  V.queries n + (∑ i ∈ range (V.queries n), (a i).size) +
    Fintype.card (RawBox V.groups (V.groupCap n)) + V.trialCharge n + V.selected n v

theorem used_le (n : ℕ) (v : Fin (V.queries n) → ℕ) : V.used n v ≤ V.resources n := by
  have h : Fintype.card (RawBox V.groups (V.groupCap n)) ≤ V.candidates n :=
    Tableau.Tape.GridClause.Layout.Joint.Source.Certificate.raw_terms_le
      V.start V.accept V.rule V.steps n
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add le_rfl (V.answer_bits n)) h) (V.trial_le n)) (V.selected_bound n v)

theorem direct_profile :
    NatPolynomial V.queries ∧ NatPolynomial V.resources ∧
      ∀ n (v : Fin (V.queries n) → ℕ), (∀ i, v i = a i.val) →
        V.direct n v = V.witnesses n ∧ V.used n v ≤ V.resources n :=
  ⟨V.queries_poly,V.resources_poly,fun n v hv => ⟨V.direct_correct n v hv,V.used_le n v⟩⟩

end GraphCounts.UnaryVerifier
