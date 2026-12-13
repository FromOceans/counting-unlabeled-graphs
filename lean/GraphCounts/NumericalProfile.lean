import GraphCounts.FamilyCost

/-! End-to-end value and arithmetic charge for the numerical part of decoding.
The schedule, group scales, correction factor and oracle reads are external.
The instrumentation uses a list representation of finite sums. -/
namespace GraphCounts.Arithmetic
open Scalar Mark.Joint

def finish (m y : ℕ) := bin .div (lit y) (power (fact (lit m)) (lit 6))

theorem finish_val (m y : ℕ) : (finish m y).val = y / m.factorial^6 := rfl

theorem finish_control {ι : Type} {r m y : ι → ℕ} (hm : ∀ i, m i ≤ r i)
    (hy : ∀ i, y i ≤ 2^r i) : Controlled r (fun i => finish (m i) (y i)) :=
  (input .var hy).bin ((tiny hm).fact.power (constant 6) ⟨_,.const 6,fun _ => le_rfl⟩) .div

end GraphCounts.Arithmetic

namespace GraphCounts.UnaryVerifier
open Arithmetic Mark.Joint
variable {A Q : Type} [Fintype A] [Fintype Q] (V : UnaryVerifier A Q)

noncomputable def numerical (n : ℕ) (v : Fin (V.queries n) → ℕ) :=
  let y := V.sumRun n v
  let z := finish (V.steps n+1) y.1
  (z.val,y.2 + cost z.log)

theorem numerical_eq (n : ℕ) (v : Fin (V.queries n) → ℕ) :
    (V.numerical n v).1 = V.direct n v := by
  simp only [numerical,finish_val,sumRun,gather_val,perTarget,family_out,direct]

theorem numerical_profile :
    ∃ P, NatPolynomial P ∧ NatPolynomial V.queries ∧
      ∀ n (v : Fin (V.queries n) → ℕ), (∀ i, v i = a i.val) →
        (V.numerical n v).1 = V.witnesses n ∧ (V.numerical n v).2 ≤ P n := by
  obtain ⟨P,hP,g⟩ := V.sum_budget
  let R (n : ℕ) := V.steps n+1 + V.finalBits n
  have hR : NatPolynomial R := (V.steps_poly.add (.const 1)).add V.finalBits_poly
  have hm (n : ℕ) : V.steps n+1 ≤ R n := Nat.le_add_right _ _
  have hy (n : ℕ) : V.subtotal n Finset.univ ≤ 2^R n :=
    (Nat.size_le.mp (V.subtotal_bits n Finset.univ)).le.trans
      (Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _))
  obtain ⟨Q,hQ,q⟩ := finish_control hm hy
  refine ⟨_,hP.add (hQ.comp hR),V.queries_poly,?_⟩
  intro n v hv
  refine ⟨(V.numerical_eq n v).trans (V.direct_correct n v hv),?_⟩
  simp only [numerical,V.sum_out n v hv]
  exact Nat.add_le_add (g n v hv) (q n).2

end GraphCounts.UnaryVerifier
