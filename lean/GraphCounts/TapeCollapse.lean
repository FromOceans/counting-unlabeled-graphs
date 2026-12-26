import GraphCounts.TapeDecisionClasses

/-! Final single-tape statements. There are no simulation hypotheses.
All decision and counting classes below use binary inputs on one
semi-infinite tape, with a second input track for witnesses. -/
namespace GraphCounts.WordTape
open Binary Padding

theorem graph_iff_counting : GraphTapePoly ↔ FunctionE = CountingE := by
  rw [show FunctionE = FE from funext fun f => propext (function_iff f),
    show CountingE = SharpE from funext fun f => propext (counting_iff f)]
  exact graph_iff_FE_eq_SharpE

theorem graph_iff_half : GraphTapePoly ↔ DecisionE = HalfE := by
  rw [show DecisionE = DetE from funext fun f => propext (decision_iff f),
    show HalfE = MiddleE from funext fun f => propext (half_iff f)]
  exact graph_iff_middle

theorem graph_iff_probe : GraphTapePoly ↔ DecisionE binaryProbe :=
  graph_iff_binary_probe.trans (decision_iff _).symm

theorem decision_exists {L : Word → Prop} (h : DecisionE L) : ExistsE L :=
  (exists_iff L).mpr (det_nondet ((decision_iff L).mp h))

theorem exists_vote {L : Word → Prop} (h : ExistsE L) : VoteE L :=
  (vote_iff L).mpr (threshold_majority (nondet_threshold ((exists_iff L).mp h)))

theorem vote_half {L : Word → Prop} (h : VoteE L) : HalfE L :=
  (half_iff L).mpr (majority_middle ((vote_iff L).mp h))

theorem graph_implies_E_eq_NE (h : GraphTapePoly) : DecisionE = ExistsE := by
  funext L
  refine propext ⟨decision_exists,fun v => ?_⟩
  rw [graph_iff_half.mp h]
  exact vote_half (exists_vote v)

theorem separation_chain :
    (DecisionE ≠ ExistsE → DecisionE ≠ VoteE) ∧
    (DecisionE ≠ VoteE → DecisionE ≠ HalfE) ∧
    (DecisionE ≠ HalfE ↔ ¬ GraphTapePoly) ∧
    (¬ GraphTapePoly ↔ FunctionE ≠ CountingE) := by
  refine ⟨?_,?_,(not_congr graph_iff_half).symm,not_congr graph_iff_counting⟩
  · intro h e
    apply h
    funext L
    refine propext ⟨decision_exists,fun v => ?_⟩
    rw [e]
    exact exists_vote v
  · intro h e
    apply h
    funext L
    refine propext ⟨fun v => exists_vote (decision_exists v),fun v => ?_⟩
    rw [e]
    exact vote_half v

theorem exact_hardness :
    ¬ GraphTapePoly ↔ ∃ L : Word → Prop, HalfE L ∧ ¬ DecisionE L :=
  ⟨fun h => ⟨binaryProbe,(half_iff _).mpr binary_probe_middle,fun v => h (graph_iff_probe.mpr v)⟩,
    fun ⟨_,v,t⟩ g => t (by rw [graph_iff_half.mp g]; exact v)⟩

end GraphCounts.WordTape
