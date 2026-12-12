import GraphCounts.InfiniteTape

/-! Fixed polynomial-time verifiers on unary inputs. The reduction identity
and the resource bounds here concern graph queries, answer bits and target
enumeration. They do not charge the arithmetic in the decoder. -/
namespace GraphCounts
open Tableau.Tape Tableau.Tape.Unary Mark.Joint
open Tableau.Tape.GridClause.Layout.Joint.Source.Certificate

structure UnaryVerifier (A Q : Type) where
  codec : Codec A
  start : Q
  rule : Rule A Q
  halt : Q → Prop
  accept : Q → Prop
  length : ℕ → ℕ
  time : ℕ → ℕ
  length_poly : NatPolynomial length
  time_poly : NatPolynomial time
  absorbing : Absorbing rule halt
  finishes : ∀ n, Finishes rule start halt codec n (length n) (time n)

namespace UnaryVerifier
variable {A Q : Type} (V : UnaryVerifier A Q)

noncomputable def witnesses (n : ℕ) :=
  Unary.count V.rule V.start V.halt V.codec n (V.length n) V.accept

def steps (n : ℕ) := V.time n + n + V.length n

theorem steps_poly : NatPolynomial V.steps :=
  (V.time_poly.add .var).add V.length_poly

theorem padded (n : ℕ) :
    Finishes V.rule V.start V.halt V.codec n (V.length n) (V.steps n) := by
  intro w
  obtain ⟨t,ht,h⟩ := V.finishes n w
  exact ⟨t,by unfold steps; omega,h⟩

theorem bounded_count (n : ℕ) :
    V.witnesses n =
      Nat.card (Winners V.codec n (V.length n) V.start V.accept V.rule (V.steps n)) :=
  count_eq _ _ _ _ _ _ _ V.absorbing (V.padded n)

theorem witnesses_le (n : ℕ) : V.witnesses n ≤ 2 ^ V.length n := by
  unfold witnesses Unary.count
  refine (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective).trans ?_
  simp

variable [Fintype A] [Fintype Q]
noncomputable def queries := prefixLength V.start V.accept V.rule V.steps
noncomputable def answerBits := bitLength V.start V.accept V.rule V.steps
noncomputable def candidates := terms V.start V.accept V.rule V.steps

theorem queries_poly : NatPolynomial V.queries := prefix_poly _ _ _ _ V.steps_poly
theorem answerBits_poly : NatPolynomial V.answerBits := bits_poly _ _ _ _ V.steps_poly
theorem candidates_poly : NatPolynomial V.candidates := terms_poly _ _ _ _ V.steps_poly

theorem answer_bits (n : ℕ) :
    (∑ i ∈ Finset.range (V.queries n), (a i).size) ≤ V.answerBits n :=
  bits_le _ _ _ _ _

noncomputable def decode (n : ℕ) (v : Fin (V.queries n) → ℕ) :=
  recover V.codec n (V.length n) V.start V.accept V.rule (V.steps n) v

theorem decode_correct (n : ℕ) (v : Fin (V.queries n) → ℕ) (hv : ∀ i, v i = a i.val) :
    V.decode n v = V.witnesses n := by
  rw [V.bounded_count]
  exact recover_certificates _ _ _ _ _ _ _ (by unfold steps; omega) (by unfold steps; omega) v hv

theorem graph_prefix :
    NatPolynomial V.queries ∧ NatPolynomial V.answerBits ∧
    ∀ n, (∑ i ∈ Finset.range (V.queries n), (a i).size) ≤ V.answerBits n ∧
      V.decode n (fun i => a i.val) = V.witnesses n :=
  ⟨V.queries_poly,V.answerBits_poly,fun n => ⟨V.answer_bits n,V.decode_correct n _ (fun _ => rfl)⟩⟩

end UnaryVerifier
end GraphCounts
