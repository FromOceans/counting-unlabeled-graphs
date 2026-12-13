import GraphCounts.LayoutBounds

/-! Account for the cost of producing every graph answer in the prescribed
prefix. No running-time bound for evaluating the local decoder is assumed
in the prefix lemmas. -/
namespace GraphCounts
open Mark.Joint Finset

theorem polynomial_envelope {p : ℕ → ℕ} (hp : NatPolynomial p) :
    ∃ C D : ℕ, ∀ n, p n ≤ C * (n+1)^D := by
  induction hp with
  | const c => exact ⟨c,0,by simp⟩
  | var => exact ⟨1,1,by simp⟩
  | @add f g _ _ a b =>
    obtain ⟨c,d,h⟩ := a
    obtain ⟨e,k,l⟩ := b
    refine ⟨c+e,max d k,fun n => ?_⟩
    rw [Nat.add_mul]
    exact Nat.add_le_add ((h n).trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by omega) (le_max_left _ _))))
      ((l n).trans (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_right (by omega) (le_max_right _ _))))
  | @mul f g _ _ a b =>
    obtain ⟨c,d,h⟩ := a
    obtain ⟨e,k,l⟩ := b
    refine ⟨c*e,d+k,fun n => ?_⟩
    apply (Nat.mul_le_mul (h n) (l n)).trans
    rw [pow_add]
    exact le_of_eq (by ring)

namespace UnaryVerifier
open Decode Decode.Row Decode.Row.Tables
variable {A Q : Type} [Fintype A] [Fintype Q] (V : UnaryVerifier A Q)

noncomputable def prefixCost (cost : ℕ → ℕ) (q : ℕ) :=
  ∑ i ∈ range q, (i+1 + cost i + (a i).size)

theorem prefixCost_le {cost p : ℕ → ℕ} (hp : NatPolynomial p) (hc : ∀ i, cost i ≤ p i)
    (n : ℕ) :
    prefixCost cost (V.queries n) ≤
      V.queries n * (V.queries n + p (V.queries n)) + V.answerBits n := by
  unfold prefixCost
  rw [sum_add_distrib]
  apply Nat.add_le_add _ (V.answer_bits n)
  have h (i) (hi : i ∈ range (V.queries n)) :
      i+1+cost i ≤ V.queries n + p (V.queries n) :=
    Nat.add_le_add (mem_range.mp hi) ((hc i).trans (poly_mono hp (mem_range.mp hi).le))
  apply (sum_le_sum h).trans
  rw [sum_const,card_range,smul_eq_mul]

noncomputable def profile (n : ℕ) :=
  V.resources n + V.scaleBits n + V.digitBound n + V.mergeBits n + V.familyBits n +
    V.finalBits n + V.filterCap n + rowLimit 6 (V.steps n + 1)

theorem profile_poly : NatPolynomial V.profile :=
  ((((((V.resources_poly.add V.scaleBits_poly).add V.digitBound_poly).add
    V.mergeBits_poly).add V.familyBits_poly).add V.finalBits_poly).add
      V.filter_poly).add ((rowLimit_poly 6).comp (V.steps_poly.add (.const 1)))

noncomputable def evaluate (graph : ℕ → ℕ) (n : ℕ) :=
  V.scan n (fun i => graph i.val)

theorem evaluate_correct (graph : ℕ → ℕ) (hg : ∀ i, graph i = a i) :
    V.evaluate graph = V.witnesses :=
  funext fun n => V.scan_correct n _ (fun i => hg i.val)

/-- Enclose the query count, answer production and separately established
resource estimates by one ordinary monomial. This does not charge the
remaining local operations or assert FP membership. -/
theorem compose_profile (graph cost p : ℕ → ℕ) (hg : ∀ i, graph i = a i)
    (hp : NatPolynomial p) (hc : ∀ i, cost i ≤ p i) :
    ∃ C D : ℕ, ∀ n,
      V.evaluate graph n = V.witnesses n ∧
      V.queries n + prefixCost cost (V.queries n) + V.profile n ≤ C*(n+1)^D := by
  have q := V.queries_poly
  have h := (q.add ((q.mul (q.add (hp.comp q))).add V.answerBits_poly)).add V.profile_poly
  obtain ⟨C,D,b⟩ := polynomial_envelope h
  exact ⟨C,D,fun n => ⟨congrFun (V.evaluate_correct graph hg) n,
    (Nat.add_le_add_right (Nat.add_le_add_left (V.prefixCost_le hp hc n) _) _).trans (b n)⟩⟩

end UnaryVerifier
end GraphCounts
