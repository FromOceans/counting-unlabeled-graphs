import GraphCounts.PrimeQuantize

/-! Integer slopes and a rounded intercept suffice for rational factors.
Drop the odd correction, retaining its explicit one-sided error. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset Decode
open scoped Classical
noncomputable section

open Extremal
variable {n q : ℕ} {L : List ℕ}

def tiltDot (q : ℕ) (z x : Point n) :=
  ∑ i, (i.val+1).totient*((q*z i)*x i)
def tangentCost (q : ℕ) (z : Point n) :=
  ∑ i, (i.val+1).totient*((q*z i)*(q*z i))

theorem odd_mass (L : List ℕ) : oddCount L ≤ L.sum := by
  induction L with
  | nil => simp [oddCount]
  | cons x L ih => exact Nat.add_le_add (Nat.mod_le x 2) ih

theorem tangent_above (q : ℕ) (z : Point n) (h : ∀ i ∈ L, 0 < i ∧ i ≤ n)
    (y : L.sum = n) :
    tiltDot q z (profileList n L) ≤ energy L + (n+1)/2 + tangentCost q z / 2 := by
  let x := profileList n L
  have t : 2 * tiltDot q z x ≤ 2 * energy L + oddCount L + tangentCost q z := by
    rw [← charge_square h,tiltDot,tangentCost,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro i _
    have a : 2*((q*z i)*x i) ≤ x i*x i + (q*z i)*(q*z i) := by
      rcases le_total (q*z i) (x i) with b|b <;> nlinarith
    change 2*((i.val+1).totient*((q*z i)*x i)) ≤ (i.val+1).totient*(x i*x i) + _
    nlinarith only [Nat.mul_le_mul_left (i.val+1).totient a]
  have b := odd_mass L
  unfold x at t
  omega

theorem tangent_round {x q : ℕ} (h : 0 < q) :
    x*x + (q*(x/q))*(q*(x/q)) ≤ 2*((q*(x/q))*x)+q*x := by
  have b := Nat.mod_lt x h
  have c := Nat.mod_add_div x q
  nlinarith [Nat.mul_le_mul_left (x%q) b.le,Nat.mul_le_mul_left q (Nat.mod_le x q),
    congrArg (fun y => y*y) c]

theorem tangent_below (a : 0 < q) (h : ∀ i ∈ L, 0 < i ∧ i ≤ n) (y : L.sum = n) :
    let x := profileList n L
    let z := quantize q x
    energy L + tangentCost q z / 2 ≤ q*n/2 + tiltDot q z x := by
  let x := profileList n L
  let z := quantize q x
  have t : 2*energy L + oddCount L + tangentCost q z ≤ 2*tiltDot q z x + q*phiCharge x := by
    rw [← charge_square h,tangentCost,tiltDot,phiCharge,mul_sum,mul_sum,
      ← sum_add_distrib,← sum_add_distrib]
    apply sum_le_sum
    intro i _
    change (i.val+1).totient*(x i*x i) + _ ≤ _
    unfold z quantize
    nlinarith only [Nat.mul_le_mul_left (i.val+1).totient (tangent_round (x := x i) a)]
  rw [show phiCharge x = n from (charge_exact h).trans y] at t
  change energy L + tangentCost q z / 2 ≤ q*n/2 + tiltDot q z x
  omega

end
end GraphCounts.BitLayer.OnePass.Cut
