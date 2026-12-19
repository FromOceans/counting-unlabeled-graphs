import GraphCounts.PostprocessCompose
import GraphCounts.PrefixLoop
import GraphCounts.PolynomialCounter

/-! Conditional reduction on finite stacks. The uniform generator is
an explicit premise. Graph prefix construction and the interpreter
are both implemented here, without an abstract oracle charge. -/
namespace GraphCounts
open While Binary

def FiniteDecoder.Uniform (D : FiniteDecoder) :=
  StackPoly (fun n => (D.integrated n).1)

def GraphStackPoly := StackPoly (fun n => (a n).bits)

theorem FiniteDecoder.Postprocess.reduce {D : FiniteDecoder} {f r : ℕ → ℕ}
    (h : D.Postprocess f r) (hr : Mark.Joint.NatPolynomial r) (u : D.Uniform)
    (g : GraphStackPoly) : StackPoly (fun n => (f n).bits) :=
  h.compose hr u ((StackPoly.graph_prefix g).comp D.width.poly)

theorem stack_counting {f : ℕ → ℕ} (h : UnaryCounting f) :
    ∃ (D : FiniteDecoder) (r : ℕ → ℕ), Mark.Joint.NatPolynomial r ∧ D.Postprocess f r ∧
      (D.Uniform → GraphStackPoly → StackPoly (fun n => (f n).bits)) := by
  obtain ⟨D,r,hr,b⟩ := postprocess_counting h
  exact ⟨D,r,hr,b,b.reduce hr⟩

def While.flag : Act (Bool ⊕ Unit) Bool := fun w _ => .push (w (.inl false)).isSome

theorem While.StackPoly.nonempty {f : ℕ → Word} (h : StackPoly f) :
    StackPoly (fun n => [!(f n).isEmpty]) := by
  apply StackPoly.combine h StackPoly.empty (.act flag) (.inr ()) (Mark.Joint.NatPolynomial.const 1)
  intro n
  refine ⟨_,(Exec.act flag _).within,?_⟩
  cases f n <;> rfl

theorem stack_language {L : ℕ → Prop} (h : UnaryLanguage L) :
    ∃ (D : FiniteDecoder) (b : ℕ → Bool), (∀ n, b n = true ↔ L n) ∧
      (D.Uniform → GraphStackPoly → StackPoly (fun n => [b n])) := by
  obtain ⟨f,hf,e⟩ := (language_iff L).mp h
  obtain ⟨D,_,_,_,t⟩ := stack_counting hf
  exact ⟨D,fun n => !(f n).bits.isEmpty,fun n => (nonempty_bits _).trans (e n).symm,
    fun u g => (t u g).nonempty⟩

theorem stack_hardness {f : ℕ → ℕ} (h : UnaryCounting f)
    (hard : ¬ TapePoly (fun n => (f n).bits)) :
    ∃ (D : FiniteDecoder) (r : ℕ → ℕ), Mark.Joint.NatPolynomial r ∧ D.Postprocess f r ∧
      (D.Uniform → ¬ GraphStackPoly) := by
  obtain ⟨D,r,hr,b,t⟩ := stack_counting h
  exact ⟨D,r,hr,b,fun u g => hard (t u g).tape⟩

end GraphCounts
