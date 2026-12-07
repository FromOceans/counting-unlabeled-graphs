import GraphCounts.Prefix
import Mathlib.Data.Nat.ModEq

namespace GraphCounts.Decode
open Finset

/-- Coefficients in increasing order, including the zero coefficients. -/
def pack (b : ℕ) : List ℕ → ℕ
  | [] => 0
  | x :: xs => x + b * pack b xs

theorem read_digit {b : ℕ} (hb : 0 < b) (xs : List ℕ) (small : ∀ x ∈ xs, x < b)
    (i : ℕ) : (pack b xs / b^i) % b = xs[i]?.getD 0 := by
  induction xs generalizing i with
  | nil => simp [pack]
  | cons x xs ih =>
    have hx := small x (by simp)
    have hs : ∀ y ∈ xs, y < b := fun y hy => small y (by simp [hy])
    cases i with
    | zero => simp [pack, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
    | succ i =>
      rw [pack, pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hb,
        Nat.div_eq_of_lt hx, zero_add, ih hs]
      simp

/-- One reverse-elimination step for the mixed G-matrix encoding.
    The short-vector separation condition is an input, not an axiom. -/
theorem peel {α : Type} (p : ℕ) (hp : 0 < p) (code : α → ℕ)
    (sep : Function.Injective (fun u => code u % p))
    {x y : α} {u v : ℕ} (he : code x + p*u = code y + p*v) :
    x = y ∧ u = v := by
  have h := congrArg (fun z => z % p) he
  simp only [Nat.add_mul_mod_self_left] at h
  have hxy : x = y := sep h
  subst y
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left hp (Nat.add_left_cancel he)⟩

/-- Agreement test from Lemma 6, using integer error budgets. The index
    type may be the product of the two row sets (including repetitions). -/
theorem agreement {α : Type} (s : Finset α) (matchRow : α → Prop)
    [DecidablePred matchRow] (score : α → ℕ) {base err : ℕ}
    (budget : s.card * err < base)
    (fits : ∀ i ∈ s, let z := if matchRow i then base else 0
                     z ≤ score i ∧ score i ≤ z + err) :
    (∑ i ∈ s, score i) / base = (s.filter matchRow).card := by
  let z := fun i => if matchRow i then base else 0
  have eq : ∑ i ∈ s, z i = (s.filter matchRow).card * base := by
    unfold z
    rw [← sum_filter, sum_const, smul_eq_mul]
  apply Nat.div_eq_of_lt_le
  · rw [← eq]
    exact sum_le_sum fun i hi => (fits i hi).1
  · have hu := sum_le_sum (s := s) (f := score) (g := fun i => z i + err)
      (fun i hi => (fits i hi).2)
    rw [sum_add_distrib, eq, sum_const, smul_eq_mul] at hu
    rw [Nat.add_mul, one_mul]
    omega

/-- Marking d-cycles. Removing r equal cycles subtracts exactly r gcd terms. -/
def F (e : ℕ) (L : List ℕ) := (L.map (Nat.gcd e)).sum

theorem restore (e d r : ℕ) (L : List ℕ) :
    F e (List.replicate r d ++ L) = r * Nat.gcd e d + F e L := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [List.replicate_succ, List.cons_append]
    change Nat.gcd e d + F e (List.replicate r d ++ L) = _
    rw [ih, Nat.succ_mul]
    omega

theorem shifted (e d r : ℕ) (L : List ℕ) :
    (F e (List.replicate r d ++ L) : ℤ) -
        ((r : ℤ) + L.length) * (Nat.gcd e d : ℤ) =
    (F e L : ℤ) - (L.length : ℤ) * (Nat.gcd e d : ℤ) := by
  rw [restore, Nat.cast_add, Nat.cast_mul]
  ring

end GraphCounts.Decode
