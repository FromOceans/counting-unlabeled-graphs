import GraphCounts.FamilyCode

/-! Compile a finite decoder before reading any graph answers. A source
outside the prescribed prefix is replaced by zero, exactly as in lookup. -/
namespace GraphCounts.Register.Code
open Arithmetic Mark.Joint Decode.Row

def core {c t : ℕ} (P : StaticPlan c t 6) (n q d : ℕ) : Code ℕ Unit :=
  (targetsCode (P.test n q d) (Tables.groupBudget (d+1) 6) (P.factor d)).seq
    (finishCode (d+1))

def prefixCode (k : ℕ) (p : Code ℕ Unit) : Code (Fin k) Unit :=
  p.rewire fun j => if h : j < k then .slot ⟨j,h⟩ else .lit 0

theorem prefix_run {k : ℕ} (p : Code ℕ Unit) (v : Fin k → ℕ) :
    (prefixCode k p).run v = p.run (UnaryVerifier.lookup v) := by
  rw [prefixCode,rewire_run]
  apply congrArg p.run
  funext j
  unfold UnaryVerifier.lookup
  split <;> rfl

def coreCap (x : ℕ) := sumCap familyCap x + x

theorem core_poly : NatPolynomial coreCap := (sumCap_poly family_poly).add .var

end GraphCounts.Register.Code

namespace GraphCounts.FiniteDecoder
open Register Register.Code

def compile (D : FiniteDecoder) (n : ℕ) : Code (Fin (D.width.eval n)) Unit :=
  prefixCode (D.width.eval n) (core D.plan n (D.length.eval n) (D.steps.eval n))

end GraphCounts.FiniteDecoder

namespace GraphCounts.UnaryVerifier
open Register Register.Code Arithmetic Decode.Row Mark.Joint
open Tableau.Tape.GridClause.Layout.Joint.Source.Certificate
variable {A Q : Type} [Fintype A] [Fintype Q] (V : UnaryVerifier A Q)

theorem targets_spec (n : ℕ) (v : Fin (V.queries n) → ℕ) (hv : ∀ i, v i = a i.val) :
    (targetsCode (V.programData.test n (V.length n) (V.steps n))
      (V.groupCap n) (V.factor n)).Within (lookup v) (V.sumRun n v) (sumCap familyCap) := by
  unfold programData
  rw [fixed_test]
  apply all_spec _ _ _ _ family_poly
  intro b
  exact family_spec _ _ _ _ (V.accurate_lookup n v hv b)

theorem core_spec (n : ℕ) (v : Fin (V.queries n) → ℕ) (hv : ∀ i, v i = a i.val) :
    (core V.programData n (V.length n) (V.steps n)).Within
      (lookup v) (V.numerical n v) coreCap :=
  within_seq (b := finish (V.steps n+1)) (sumCap_poly family_poly)
    (V.targets_spec n v hv) (finish_model _)

theorem core_profile :
    ∃ P, NatPolynomial P ∧ ∀ n (v : Fin (V.queries n) → ℕ), (∀ i, v i = a i.val) →
      let p := core V.programData n (V.length n) (V.steps n)
      p.out (lookup v) = V.witnesses n ∧ p.costAt (lookup v) ≤ P n := by
  obtain ⟨P,hP,_,b⟩ := V.numerical_profile
  refine ⟨_,core_poly.comp hP,?_⟩
  intro n v hv p
  have g := V.core_spec n v hv
  obtain ⟨e,h⟩ := b n v hv
  exact ⟨g.val.trans e,g.work.trans (poly_mono core_poly h)⟩

end GraphCounts.UnaryVerifier
