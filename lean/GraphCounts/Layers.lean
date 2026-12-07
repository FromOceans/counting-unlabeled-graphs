import GraphCounts.Prefix

/-! The carry argument in Lemma 3. The three combinatorial estimates are
    explicit hypotheses. No tail estimate or digit identity is assumed. -/
namespace GraphCounts
noncomputable section
open Finset

/-- Vertex cycles, defined independently of the action on edges. -/
def deficit {n : ℕ} (p : PermN n) : ℕ :=
  n - Nat.card (Quotient (Relation.EqvGen.setoid (fun x y : Fin n => p x = y)))

def stratum (n i : ℕ) := univ.filter (fun p : PermN n => deficit p = i)
def weight (n i : ℕ) := ∑ p ∈ stratum n i, 2 ^ E p
def cut (n i : ℕ) := n.choose 2 - n*i
def digit (n i : ℕ) := ∑ p ∈ stratum n i, 2 ^ (E p - cut n i)

theorem grouped (n : ℕ) :
    n.factorial * a n = ∑ i ∈ range (n+1), weight n i := by
  rw [burnside]
  simp only [weight, stratum, sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro p _
  have h : deficit p ∈ range (n+1) := mem_range.mpr (by unfold deficit; omega)
  rw [sum_ite_eq, if_pos h]

/-- These are the geometric inputs, separated from all base-two arithmetic. -/
structure Estimates (n : ℕ) : Prop where
  count (i : ℕ) : (stratum n i).card ≤ n ^ (2*i)
  low (p : PermN n) : cut n (deficit p) ≤ E p
  near (p : PermN n) : E p + n * deficit p ≤ n.choose 2 + 2 * deficit p ^ 2
  far (p : PermN n) : 2 * E p + n * deficit p ≤ n*n

theorem layer_eq {n : ℕ} (h : Estimates n) (i : ℕ) :
    weight n i = 2 ^ cut n i * digit n i := by
  rw [weight, digit, mul_sum]
  apply sum_congr rfl
  intro p hp
  have he := h.low p
  rw [(mem_filter.mp hp).2] at he
  rw [← Nat.pow_add, Nat.add_sub_of_le he]

/-- Uniformly charge the number of permutations to their exponents. -/
theorem exp_budget {n i b t : ℕ} (h : Estimates n) (hn : n ≤ 2 ^ b)
    (f : PermN n → ℕ) (hf : ∀ p ∈ stratum n i, f p + b * (2*i) ≤ t) :
    (∑ p ∈ stratum n i, 2 ^ f p) ≤ 2 ^ t := by
  by_cases he : (stratum n i).Nonempty
  · obtain ⟨p,hp⟩ := he
    have hb : b * (2*i) ≤ t := by have := hf p hp; omega
    calc
      _ ≤ ∑ _p ∈ stratum n i, (2 : ℕ) ^ (t - b * (2*i)) := by
        apply sum_le_sum
        intro q hq
        apply Nat.pow_le_pow_right (by decide)
        have := hf q hq
        omega
      _ = (stratum n i).card * 2 ^ (t - b * (2*i)) := by rw [sum_const, smul_eq_mul]
      _ ≤ (2 ^ b) ^ (2*i) * 2 ^ (t - b * (2*i)) :=
        Nat.mul_le_mul_right _ ((h.count i).trans (Nat.pow_le_pow_left hn _))
      _ = _ := by rw [← Nat.pow_mul, ← Nat.pow_add, Nat.add_sub_of_le hb]
  · simp [Finset.not_nonempty_iff_eq_empty.mp he]

/-- Purely numerical part of the two-regime estimate. -/
theorem budget_arithmetic {n d i e : ℕ} (hd : 1 ≤ d)
    (hn : 64*(d+1)^2 ≤ n) (hi : d < i)
    (near : e + n*i ≤ n.choose 2 + 2*i^2)
    (far : 2*e + n*i ≤ n*n) :
    e + 5*(d+1)*(2*i) + 5*(d+1) + 1 ≤ cut n d := by
  unfold cut
  have hm : n*n ≤ 2*n.choose 2 + n + 1 := by
    rw [Nat.choose_two_right]
    have h1 : n ≥ 1 := by nlinarith
    have he : n*(n-1) + n = n*n := by
      rw [Nat.mul_sub_left_distrib, Nat.mul_one, Nat.sub_add_cancel (by nlinarith)]
    omega
  apply Nat.le_sub_of_add_le
  by_cases hs : i ≤ 2*(d+1)
  · have ha := Nat.mul_le_mul_left n (show d+1 ≤ i by omega)
    have hb := Nat.mul_le_mul_left (d+1) hs
    have hc := Nat.pow_le_pow_left hs 2
    nlinarith
  · have hgap : 20*(d+1) ≤ n := by nlinarith
    have hx := Nat.mul_le_mul (show 2*d+3 ≤ i by omega) (Nat.sub_le n (20*(d+1)))
    have hy := Nat.mul_le_mul_right (n-20*(d+1)) (show 2*d+3 ≤ i by omega)
    have hz := Nat.sub_add_cancel hgap
    nlinarith [congrArg (fun j => i*j) hz, congrArg (fun j => d*j) hz]

theorem width_bound {n d : ℕ} (hd : 1 ≤ d) (hi : n ≤ 64*(d+1)^2 + 2*d) :
    n+1 ≤ 2^(5*(d+1)) := by
  have hd' : d+1 ≤ 2^d := Nat.lt_two_pow_self
  calc
    n+1 ≤ 128*(d+1)^2 := by nlinarith
    _ ≤ 2^7*(2^d)^2 := Nat.mul_le_mul_left 128 (Nat.pow_le_pow_left hd' _)
    _ ≤ 2^(5*(d+1)) := by
      rw [← Nat.pow_mul, ← Nat.pow_add]
      apply Nat.pow_le_pow_right (by decide)
      omega
end
end GraphCounts
