import GraphCounts.LiftCertificate
import GraphCounts.CountingEquivalence

/-! A single binary counting problem witnesses the reverse implication.
Leading zeros in the input are harmless. The case of zero vertices
uses the same verifier and the same factorial division. -/
namespace GraphCounts.Padding
open While While.Params Binary

noncomputable def binaryPairs (x : Word) := (value x).factorial * a (value x)

theorem pairs_sharpE : SharpE binaryPairs := by
  simpa only [PairCert.valid_count,binaryPairs] using
    lift_count PairCert.width_poly PairCert.check_valid

theorem pairs_fe_iff : FE binaryPairs ↔ GraphTapePoly :=
  (binary_iff (fun n => n.factorial * a n)).trans scaled_iff

theorem graph_iff_sharpE :
    GraphTapePoly ↔ ∀ f : Word → ℕ, SharpE f → FE f :=
  ⟨fun g _ h => graph_implies_sharpE g h,
    fun h => pairs_fe_iff.mp (h _ pairs_sharpE)⟩

theorem graph_hard_iff_sharpE :
    ¬ GraphTapePoly ↔ ∃ f : Word → ℕ, SharpE f ∧ ¬ FE f := by
  constructor
  · exact fun h => ⟨_,pairs_sharpE,fun b => h (pairs_fe_iff.mp b)⟩
  · rintro ⟨_,h,b⟩
    exact exponential_counting_hardness h b

end GraphCounts.Padding
