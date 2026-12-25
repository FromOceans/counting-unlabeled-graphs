import GraphCounts.UniformReduction

/-! Exact graph counting suffices for the unary counting and decision
classes. The hardness statements assume only a hard source problem. -/
namespace GraphCounts
open While Binary

theorem graph_implies_counting (g : GraphTapePoly) {f : ℕ → ℕ}
    (h : UnaryCounting f) : TapePoly (fun n => (f n).bits) := by
  obtain ⟨A,Q,a₀,q₀,V,rfl⟩ := h
  exact V.uniform_reduce g

theorem graph_implies_language (g : GraphTapePoly) {L : ℕ → Prop}
    (h : UnaryLanguage L) :
    ∃ b : ℕ → Bool, (∀ n, b n = true ↔ L n) ∧ TapePoly (fun n => [b n]) := by
  obtain ⟨f,hf,e⟩ := (language_iff L).mp h
  exact ⟨fun n => !(f n).bits.isEmpty,fun n => (nonempty_bits _).trans (e n).symm,
    (TapePoly.stack (graph_implies_counting g hf)).nonempty.tape⟩

theorem counting_hardness {f : ℕ → ℕ} (h : UnaryCounting f)
    (hard : ¬ TapePoly (fun n => (f n).bits)) : ¬ GraphTapePoly :=
  fun g => hard (graph_implies_counting g h)

theorem language_hardness {L : ℕ → Prop} (h : UnaryLanguage L)
    (hard : ∀ b : ℕ → Bool, (∀ n, b n = true ↔ L n) → ¬ TapePoly (fun n => [b n])) :
    ¬ GraphTapePoly := by
  intro g
  obtain ⟨b,e,t⟩ := graph_implies_language g h
  exact hard b e t

theorem multitape_counting_hardness {f : ℕ → ℕ} (h : Many.Counting f)
    (hard : ¬ TapePoly (fun n => (f n).bits)) : ¬ GraphTapePoly :=
  counting_hardness (Many.counting_unary h) hard

theorem multitape_language_hardness {L : ℕ → Prop} (h : Many.Language L)
    (hard : ∀ b : ℕ → Bool, (∀ n, b n = true ↔ L n) → ¬ TapePoly (fun n => [b n])) :
    ¬ GraphTapePoly :=
  language_hardness (Many.language_unary h) hard

end GraphCounts
