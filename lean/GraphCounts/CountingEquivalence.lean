import GraphCounts.PairMachine

/-! Exact graph counting is polynomial time if and only if every
unary witness count is polynomial time. The witness count used in
the reverse direction is scaled by n factorial. -/
namespace GraphCounts
open While While.Params

theorem scaled_iff :
    TapePoly (fun n => (n.factorial * a n).bits) ↔ GraphTapePoly := by
  have v : root.Small (fun n => n) := root_poly .var
  constructor
  · intro h
    have u : root.Large (fun n => n.factorial * a n) := v.apply_word h.stack
    have t : root.Large a := by
      simpa only [Nat.mul_div_cancel_left _ (Nat.factorial_pos _)] using u.div v.fact
    exact (to_stack t).tape
  · intro h
    have u : root.Large a := v.apply_word (TapePoly.stack h)
    exact (to_stack (v.fact.mul u)).tape

theorem graph_iff_unary_counting :
    GraphTapePoly ↔ ∀ f : ℕ → ℕ, UnaryCounting f → TapePoly (fun n => (f n).bits) :=
  ⟨fun g _ h => graph_implies_counting g h,
    fun h => scaled_iff.mp (h _ PairCert.scaled_counting)⟩

theorem graph_hard_iff :
    ¬ GraphTapePoly ↔ ∃ f : ℕ → ℕ, UnaryCounting f ∧ ¬ TapePoly (fun n => (f n).bits) := by
  constructor
  · exact fun h => ⟨_,PairCert.scaled_counting,fun t => h (scaled_iff.mp t)⟩
  · rintro ⟨_,h,t⟩
    exact counting_hardness h t

end GraphCounts
