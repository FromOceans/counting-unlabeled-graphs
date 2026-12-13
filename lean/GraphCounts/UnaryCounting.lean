import GraphCounts.FiniteDecoder

/-! Represent unary counting and decision problems using the tape model.
The truth-table representation below bounds the query and answer lengths.
A separate bit-cost theorem is needed for polynomial-time reducibility. -/
namespace GraphCounts
open Tableau.Tape Mark.Joint Finset

def UnaryCounting (f : ℕ → ℕ) : Prop :=
  ∃ (A Q : Type) (_ : Fintype A) (_ : Fintype Q) (V : UnaryVerifier A Q), V.witnesses = f

def UnaryLanguage (L : ℕ → Prop) : Prop :=
  ∃ (A Q : Type) (_ : Fintype A) (_ : Fintype Q) (V : UnaryVerifier A Q), ∀ n,
    L n ↔ ∃ w : Fin (V.length n) → Bool,
      Unary.Accepts V.rule V.start V.halt V.codec n (V.length n) V.accept w

theorem language_iff (L : ℕ → Prop) :
    UnaryLanguage L ↔ ∃ f, UnaryCounting f ∧ ∀ n, L n ↔ 0 < f n := by
  have e {A Q : Type} (V : UnaryVerifier A Q) (n : ℕ) :
      0 < V.witnesses n ↔ ∃ w : Fin (V.length n) → Bool,
        Unary.Accepts V.rule V.start V.halt V.codec n (V.length n) V.accept w := by
    unfold UnaryVerifier.witnesses Unary.count
    rw [Nat.card_pos_iff]
    simp
    intros
    infer_instance
  constructor
  · rintro ⟨A,Q,a₀,q₀,V,h⟩
    exact ⟨V.witnesses,⟨A,Q,a₀,q₀,V,rfl⟩,fun n => (h n).trans (e V n).symm⟩
  · rintro ⟨_,⟨A,Q,a₀,q₀,V,rfl⟩,h⟩
    exact ⟨A,Q,a₀,q₀,V,fun n => (h n).trans (e V n)⟩

namespace FiniteDecoder
def withOracle (P : FiniteDecoder) (oracle : ℕ → ℕ) (n : ℕ) :=
  P.run n (P.collect oracle n)

def decideWith (P : FiniteDecoder) (oracle : ℕ → ℕ) (n : ℕ) :=
  decide (0 < P.withOracle oracle n)

theorem collect_size (P : FiniteDecoder) (oracle : ℕ → ℕ) (n : ℕ) :
    (P.collect oracle n).size = P.width.eval n := by simp [collect]

theorem collect_get (P : FiniteDecoder) (oracle : ℕ → ℕ) (n i : ℕ)
    (hi : i < P.width.eval n) : (P.collect oracle n)[i]? = some (oracle i) := by
  simp [collect,hi]

theorem query_bits (P : FiniteDecoder) :
    ∃ C D : ℕ, ∀ n,
      P.width.eval n + (∑ i ∈ range (P.width.eval n), (a i).size) ≤ C*(n+1)^D := by
  have q := P.width.poly
  obtain ⟨C,D,b⟩ := polynomial_envelope (q.add (q.mul (q.square.add (.const 1))))
  exact ⟨C,D,fun n => (Nat.add_le_add_left
    (Tableau.Tape.GridClause.Layout.Joint.Source.prefix_bits _) _).trans (b n)⟩

end FiniteDecoder

theorem unary_counting_prefix {f : ℕ → ℕ} (h : UnaryCounting f) :
    ∃ P : FiniteDecoder, ∀ n (g : ℕ → ℕ), (∀ i < P.width.eval n, g i = a i) →
      P.withOracle g n = f n := by
  obtain ⟨A,Q,a₀,q₀,V,rfl⟩ := h
  letI := a₀
  letI := q₀
  obtain ⟨P,_,hp⟩ := V.finite_decoder
  refine ⟨P,fun n g hg => hp n _ ?_⟩
  intro i hi
  rw [P.collect_get _ _ _ hi,hg i hi]

theorem unary_language_prefix {L : ℕ → Prop} (h : UnaryLanguage L) :
    ∃ P : FiniteDecoder, ∀ n (g : ℕ → ℕ), (∀ i < P.width.eval n, g i = a i) →
      (P.decideWith g n = true ↔ L n) := by
  obtain ⟨f,hf,e⟩ := (language_iff L).mp h
  obtain ⟨P,hp⟩ := unary_counting_prefix hf
  refine ⟨P,fun n g hg => ?_⟩
  rw [FiniteDecoder.decideWith,decide_eq_true_eq,hp n g hg,e]

end GraphCounts
