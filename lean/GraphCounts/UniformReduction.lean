import GraphCounts.SchemeMachine

/-! The single-tape reduction for every unary verifier. The target
enumeration, all filtering and the common correction are computed here.
There is no uniformity or enumeration premise on the decoder. -/
namespace GraphCounts.UnaryVerifier
open Decode Decode.Row Finset While While.Params
open Tableau.Tape.GridClause.Layout.Joint.Source.Certificate
variable {A Q : Type} [Fintype A] [Fintype Q] (V : UnaryVerifier A Q)

theorem factor_large : root.Large V.factor :=
  correction_large (machine V.start V.accept V.rule) (root_poly V.steps_poly).succ

theorem verifier_filter :
    root.FilterData (fun n => pass V.codec n (V.length n) V.start V.accept V.rule (V.steps n)) := by
  simp only [← fixed_test]
  exact static_filter (fixedPlan V.codec V.start V.accept V.rule)
    (root_poly .var) (root_poly V.length_poly) (root_poly V.steps_poly)

theorem numerator_large (g : GraphTapePoly) :
    root.Large (fun n => ∑ b : V.Targets n,
      directFamilies a (sizes b.val) (target b.val) (V.factor n)) :=
  accepted_large g (root_poly V.groupCap_poly) V.factor_large _ V.verifier_filter

theorem uniform_reduce (g : GraphTapePoly) :
    TapePoly (fun n => (V.witnesses n).bits) := by
  have d := ((root_poly V.steps_poly).succ.fact).pow (Small.const root 6)
  have e := (V.numerator_large g).div d
  have h : root.Large V.witnesses := by simpa only [V.family_sum] using e
  exact (to_stack h).tape

end GraphCounts.UnaryVerifier
