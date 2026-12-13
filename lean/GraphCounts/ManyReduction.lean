import GraphCounts.ManyVerifier

/-! The same graph reduction applies to a fixed finite family of two-way
tapes. The decoder is chosen before the graph oracle. -/
namespace GraphCounts.Many
open Mark.Joint

def Counting (f : ℕ → ℕ) : Prop :=
  ∃ (I A Q : Type) (_ : Fintype I) (_ : Fintype A) (_ : Fintype Q)
    (V : Verifier I A Q), V.count = f

def Language (L : ℕ → Prop) : Prop :=
  ∃ (I A Q : Type) (_ : Fintype I) (_ : Fintype A) (_ : Fintype Q)
    (V : Verifier I A Q), ∀ n, L n ↔ ∃ w, V.wins n w

theorem counting_unary {f : ℕ → ℕ} (h : Counting f) : UnaryCounting f := by
  classical
  obtain ⟨I,A,Q,_,_,_,V,rfl⟩ := h
  rw [← V.count_eq]
  exact V.simulate.unary

theorem language_unary {L : ℕ → Prop} (h : Language L) : UnaryLanguage L := by
  obtain ⟨I,A,Q,i,a,q,V,e⟩ := h
  refine (language_iff _).mpr ⟨V.count,counting_unary ⟨I,A,Q,i,a,q,V,rfl⟩,?_⟩
  intro n
  rw [e,Verifier.count,Nat.card_pos_iff]
  simp
  intros
  infer_instance

theorem counting_reduction {f : ℕ → ℕ} (h : Counting f) :
    ∃ D : FiniteDecoder, ∀ p, NatPolynomial p → ∃ C d : ℕ,
      ∀ g, AnswersWithin g p → ∀ n,
        (D.serialSolve g n).1 = (f n).bits ∧ (D.serialSolve g n).2 ≤ C*(n+1)^d :=
  serial_counting (counting_unary h)

theorem decision_reduction {L : ℕ → Prop} (h : Language L) :
    ∃ D : FiniteDecoder, ∀ p, NatPolynomial p → ∃ C d : ℕ,
      ∀ g, AnswersWithin g p → ∀ n,
        ((D.serialDecide g n).1 = true ↔ L n) ∧
          (D.serialDecide g n).2 ≤ C*(n+1)^d :=
  serial_language (language_unary h)

end GraphCounts.Many
