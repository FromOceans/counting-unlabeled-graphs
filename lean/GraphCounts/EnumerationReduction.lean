import GraphCounts.CoordinateScan

/-! A direct conditional reduction. Its hypotheses concern only the
verifier data and enumeration, with no packed program as input. -/
namespace GraphCounts.UnaryVerifier
open Decode Decode.Row Finset While While.Params
variable {A Q : Type} [Fintype A] [Fintype Q] (V : UnaryVerifier A Q)

theorem family_sum (n : ℕ) :
    (∑ b : V.Targets n, directFamilies a (sizes b.val) (target b.val) (V.factor n)) /
      (V.steps n+1).factorial ^ 6 = V.witnesses n := by
  rw [← V.decode_correct n (fun i => a i.val) (fun _ => rfl)]
  unfold decode
  open Tableau.Tape.GridClause.Layout.Joint.Source.Certificate in
    unfold recover total Layout.countMenu
  apply congrArg (fun x => x / (V.steps n+1).factorial ^ 6)
  apply sum_congr rfl
  intro b _
  rw [directFamilies_eq]
  rfl

structure Enumeration where
  count : ℕ → ℕ
  small : root.Small count
  pick : ∀ n, Fin (count n) ≃ V.Targets n
  size : ∀ j, (extend small).Small (fun y => sizes (pick y.1 y.2).val j)
  data : (extend small).TargetData (fun y => target (pick y.1 y.2).val)
  tables : (extend small).Scan (fun y => sizes (pick y.1 y.2).val)
  factor : root.Large V.factor

theorem enumeration_reduce (r : V.Enumeration) (g : GraphTapePoly) :
    TapePoly (fun n => (V.witnesses n).bits) := by
  let F := fun n (b : V.Targets n) => directFamilies a (sizes b.val) (target b.val) (V.factor n)
  have e := r.tables.families g r.size r.data (r.factor.weaken r.small)
  have h := sum_fin r.small (fun n j => F n (r.pick n j)) e
  have v := ((root_poly V.steps_poly).succ.fact).pow (Small.const root 6)
  have eq (n : ℕ) : (∑ j, F n (r.pick n j)) / (V.steps n+1).factorial ^ 6 =
      V.witnesses n := by rw [(r.pick n).sum_comp (F n)]; exact V.family_sum n
  have result : root.Large V.witnesses := by simpa only [eq] using h.div v
  exact (to_stack result).tape

theorem enumeration_hardness (r : V.Enumeration)
    (h : ¬ TapePoly (fun n => (V.witnesses n).bits)) : ¬ GraphTapePoly :=
  fun g => h (V.enumeration_reduce r g)

end GraphCounts.UnaryVerifier
