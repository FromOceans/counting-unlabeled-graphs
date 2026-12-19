import GraphCounts.StackHardness
import GraphCounts.TapeStackEquiv

/-! Reduction stated entirely for ordinary single-tape transducers.
Uniform generation of the packed program is still a premise. -/
namespace GraphCounts
open While Binary Mark.Joint

def GraphTapePoly := TapePoly (fun n => (a n).bits)

def FiniteDecoder.Generable (D : FiniteDecoder) :=
  TapePoly (fun n => (D.program n).pack)

theorem FiniteDecoder.generable_iff (D : FiniteDecoder) : D.Generable ↔ D.Uniform := by
  simp only [Generable,Uniform,D.integrated_bits,tape_iff_stack]

theorem FiniteDecoder.Postprocess.tape_reduce {D : FiniteDecoder} {f r : ℕ → ℕ}
    (h : D.Postprocess f r) (hr : NatPolynomial r) (code : D.Generable)
    (graph : GraphTapePoly) : TapePoly (fun n => (f n).bits) :=
  (h.reduce hr (D.generable_iff.mp code) (TapePoly.stack graph)).tape

theorem tape_counting_reduction {f : ℕ → ℕ} (h : UnaryCounting f) :
    ∃ (D : FiniteDecoder) (r : ℕ → ℕ), NatPolynomial r ∧ D.Postprocess f r ∧
      (D.Generable → GraphTapePoly → TapePoly (fun n => (f n).bits)) := by
  obtain ⟨D,r,hr,b,t⟩ := stack_counting h
  exact ⟨D,r,hr,b,fun u g => (t (D.generable_iff.mp u) (TapePoly.stack g)).tape⟩

theorem tape_language_reduction {L : ℕ → Prop} (h : UnaryLanguage L) :
    ∃ (D : FiniteDecoder) (b : ℕ → Bool), (∀ n, b n = true ↔ L n) ∧
      (D.Generable → GraphTapePoly → TapePoly (fun n => [b n])) := by
  obtain ⟨D,b,e,t⟩ := stack_language h
  exact ⟨D,b,e,fun u g => (t (D.generable_iff.mp u) (TapePoly.stack g)).tape⟩

theorem tape_hardness {f : ℕ → ℕ} (h : UnaryCounting f)
    (hard : ¬ TapePoly (fun n => (f n).bits)) :
    ∃ (D : FiniteDecoder) (r : ℕ → ℕ), NatPolynomial r ∧ D.Postprocess f r ∧
      (D.Generable → ¬ GraphTapePoly) := by
  obtain ⟨D,r,hr,b,t⟩ := tape_counting_reduction h
  exact ⟨D,r,hr,b,fun u g => hard (t u g)⟩

theorem many_tape_hardness {L : ℕ → Prop} (h : Many.Language L)
    (hard : ∀ b : ℕ → Bool, (∀ n, b n = true ↔ L n) → ¬ TapePoly (fun n => [b n])) :
    ∃ D : FiniteDecoder, D.Generable → ¬ GraphTapePoly := by
  obtain ⟨D,b,e,t⟩ := tape_language_reduction (Many.language_unary h)
  exact ⟨D,fun u g => hard b e (t u g)⟩

end GraphCounts
