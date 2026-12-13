import GraphCounts.StackVerifier

/-! Apply the graph reduction to a fixed finite family of stacks. -/
namespace GraphCounts.Multi.Verifier
open Mark.Joint
variable {I A Q : Type} [Fintype I] [Fintype A] [Fintype Q] (V : Verifier I A Q)

theorem unary : UnaryCounting V.count := by
  classical
  exact ⟨Symbol I A,Mode I A Q,inferInstance,inferInstance,V.tape,V.count_eq⟩

theorem language : UnaryLanguage (fun n => ∃ w, V.wins n w) := by
  refine (language_iff _).mpr ⟨V.count,V.unary,?_⟩
  intro n
  unfold count
  rw [Nat.card_pos_iff]
  simp
  intros
  infer_instance

theorem counting_reduction :
    ∃ D : FiniteDecoder, ∀ p, NatPolynomial p → ∃ C d : ℕ,
      ∀ g, AnswersWithin g p → ∀ n,
        (D.serialSolve g n).1 = (V.count n).bits ∧ (D.serialSolve g n).2 ≤ C*(n+1)^d :=
  serial_counting V.unary

theorem decision_reduction :
    ∃ D : FiniteDecoder, ∀ p, NatPolynomial p → ∃ C d : ℕ,
      ∀ g, AnswersWithin g p → ∀ n,
        ((D.serialDecide g n).1 = true ↔ ∃ w, V.wins n w) ∧
          (D.serialDecide g n).2 ≤ C*(n+1)^d :=
  serial_language V.language

end GraphCounts.Multi.Verifier
