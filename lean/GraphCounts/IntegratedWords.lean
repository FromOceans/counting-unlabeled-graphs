import GraphCounts.Overhead

/-! The returned counter now includes predicate scans, list construction,
table setup, generation, binary conversion, prefix queries and execution. -/
namespace GraphCounts
open UnaryVerifier Mark.Joint

namespace FiniteDecoder

def solveWords (D : FiniteDecoder) (g : WordOracle) (n : ℕ) :=
  let b := D.integrated n
  let xs := prefixWords g (D.width.eval n)
  let y := Stack.evaluate b.1 xs.1
  (y.1,xs.2 + (b.2 + y.2))

theorem solveWords_eq (D : FiniteDecoder) (g : WordOracle) (n : ℕ) :
    D.solveWords g n = ((D.compute g n).1,(D.compute g n).2 +
      Builder.overhead D.plan n (D.length.eval n) (D.steps.eval n)) := by
  have h {α : Type} (w : α) (x y z u : ℕ) :
      (w,x+((y+u)+z)) = (w,(x+(y+z))+u) := by congr 1; omega
  simp only [solveWords,integrated_eq,compute]
  exact h _ _ _ _ _

def decideWords (D : FiniteDecoder) (g : WordOracle) (n : ℕ) :=
  let z := D.solveWords g n
  (!z.1.isEmpty,z.2+1)

end FiniteDecoder

theorem integrated_counting {f : ℕ → ℕ} (h : UnaryCounting f) :
    ∃ D : FiniteDecoder, ∀ p, NatPolynomial p → ∃ C d : ℕ,
      ∀ g, AnswersWithin g p → ∀ n,
        (D.solveWords g n).1 = (f n).bits ∧ (D.solveWords g n).2 ≤ C*(n+1)^d := by
  obtain ⟨D,b⟩ := unary_counting_words h
  obtain ⟨P,hP,e⟩ := Builder.overhead_bound D
  refine ⟨D,?_⟩
  intro p hp
  obtain ⟨A,k,t⟩ := b p hp
  have a := (NatPolynomial.const A).mul ((NatPolynomial.var.add (.const 1)).pow k)
  obtain ⟨C,d,u⟩ := polynomial_envelope (a.add hP)
  refine ⟨C,d,?_⟩
  intro g hg n
  simp only [FiniteDecoder.solveWords_eq]
  exact ⟨(t g hg n).1,(Nat.add_le_add (t g hg n).2 (e n)).trans (u n)⟩

theorem integrated_language {L : ℕ → Prop} (h : UnaryLanguage L) :
    ∃ D : FiniteDecoder, ∀ p, NatPolynomial p → ∃ C d : ℕ,
      ∀ g, AnswersWithin g p → ∀ n,
        ((D.decideWords g n).1 = true ↔ L n) ∧ (D.decideWords g n).2 ≤ C*(n+1)^d := by
  obtain ⟨f,hf,e⟩ := (language_iff L).mp h
  obtain ⟨D,b⟩ := integrated_counting hf
  refine ⟨D,?_⟩
  intro p hp
  obtain ⟨C,d,w⟩ := b p hp
  refine ⟨C+1,d,?_⟩
  intro g hg n
  obtain ⟨a,z⟩ := w g hg n
  simp only [FiniteDecoder.decideWords,a,nonempty_bits,← e,add_mul,one_mul]
  exact ⟨trivial,Nat.add_le_add z (Nat.one_le_pow _ _ (by omega))⟩

end GraphCounts
