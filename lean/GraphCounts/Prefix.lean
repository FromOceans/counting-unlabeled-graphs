import GraphCounts.Burnside
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Exact integer arithmetic for leading bits of the graph count. -/
namespace GraphCounts
noncomputable section
open Finset

theorem edge_card (n : ℕ) : Nat.card (Edge n) = n.choose 2 := by
  let s := (univ : Finset (Fin n)).powersetCard 2
  have e : Edge n ≃ ↥s := Equiv.subtypeEquivRight (by
    intro x
    simp [s, mem_powersetCard])
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
  simp [s]

theorem graph_card (n : ℕ) : Nat.card (Graph n) = 2 ^ n.choose 2 := by
  rw [Nat.card_fun, edge_card]
  simp

theorem count_upper (n : ℕ) : a n ≤ 2 ^ n.choose 2 := by
  rw [← graph_card]
  exact Nat.card_le_card_of_surjective (Quotient.mk _) Quotient.mk_surjective

theorem count_lower (n : ℕ) : 2 ^ n.choose 2 ≤ n.factorial * a n := by
  rw [← graph_card, ← witness_card]
  let f : Graph n → Witness n := fun G => ⟨1, G, MulAction.mem_fixedBy.mpr (one_smul _ G)⟩
  exact Nat.card_le_card_of_injective f (fun _ _ h =>
    congrArg (fun w : Witness n => w.2.val) h)

theorem orbit_bound {n : ℕ} (p : PermN n) : E p ≤ n.choose 2 := by
  rw [← edge_card]
  exact Nat.card_le_card_of_surjective (Quotient.mk _) Quotient.mk_surjective

/-- Split the *actual* Burnside sum at a bit position, without a hypothesis
    about the distribution of cycle types. -/
def upperSum (n k : ℕ) :=
  ∑ p : PermN n, if k ≤ E p then 2 ^ (E p - k) else 0

def lowerSum (n k : ℕ) :=
  ∑ p : PermN n, if k ≤ E p then 0 else 2 ^ E p

theorem split_sum (n k : ℕ) :
    n.factorial * a n = 2 ^ k * upperSum n k + lowerSum n k := by
  rw [burnside, upperSum, lowerSum, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro p _
  by_cases h : k ≤ E p
  · simp [h, ← Nat.pow_add, Nat.add_sub_of_le h]
  · simp [h]

/-- Carry through the cut is explicit. This identity has no tail assumption. -/
theorem raw_prefix (n k : ℕ) :
    a n / 2 ^ k = (upperSum n k + lowerSum n k / 2 ^ k) / n.factorial := by
  have h := congrArg (fun z : ℕ => z / 2 ^ k) (split_sum n k)
  dsimp only at h
  rw [Nat.mul_add_div (by positivity : 0 < 2 ^ k)] at h
  rw [← h, Nat.div_div_eq_div_mul, Nat.mul_comm (2^k),
      Nat.mul_div_mul_left _ _ (Nat.factorial_pos _)]

theorem no_carry {n k : ℕ} (small : lowerSum n k < 2 ^ k) :
    a n / 2 ^ k = upperSum n k / n.factorial := by
  rw [raw_prefix, Nat.div_eq_of_lt small, Nat.add_zero]

theorem lowerSum_bound (n k : ℕ) : lowerSum n k ≤ n.factorial * (2^k - 1) := by
  calc
    _ ≤ ∑ _p : PermN n, (2^k - 1 : ℕ) := by
      apply sum_le_sum
      intro p _
      split
      · exact Nat.zero_le _
      · rename_i h
        have hlt : 2 ^ E p < 2 ^ k := Nat.pow_lt_pow_right (by decide) (by omega)
        omega
    _ = _ := by rw [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, smul_eq_mul]

/-- Ignoring all terms below the cut can change the raw prefix by at most one. -/
theorem prefix_bracket (n k : ℕ) :
    upperSum n k / n.factorial ≤ a n / 2 ^ k ∧
    a n / 2 ^ k ≤ upperSum n k / n.factorial + 1 := by
  have hf := Nat.factorial_pos n
  have hk : 0 < 2 ^ k := by positivity
  have h : lowerSum n k / 2 ^ k < n.factorial := by
    apply (Nat.div_lt_iff_lt_mul hk).mpr
    exact lt_of_le_of_lt (lowerSum_bound n k)
      (Nat.mul_lt_mul_of_pos_left (by omega) hf)
  rw [raw_prefix]
  constructor
  · exact Nat.div_le_div_right (Nat.le_add_right _ _)
  · have h' := Nat.div_le_div_right (c := n.factorial)
        (Nat.add_le_add_left h.le (upperSum n k))
    simpa only [Nat.add_div_right _ hf] using h'

/-- Exact test for whether the single possible carry is present. -/
theorem carry_criterion (n k : ℕ) :
    a n / 2 ^ k = upperSum n k / n.factorial ↔
    upperSum n k % n.factorial + lowerSum n k / 2 ^ k < n.factorial := by
  have hf := Nat.factorial_pos n
  rw [raw_prefix]
  generalize upperSum n k = x
  generalize lowerSum n k / 2 ^ k = y
  have h : (x + y) / n.factorial =
      x / n.factorial + (x % n.factorial + y) / n.factorial := by
    rw [← Nat.mul_add_div hf (x / n.factorial) (x % n.factorial + y),
        ← Nat.add_assoc, Nat.div_add_mod]
  rw [h]
  have hn := Nat.div_lt_iff_lt_mul (x := x % n.factorial + y) (y := 1) hf
  rw [one_mul] at hn
  rw [← hn]
  generalize (x % n.factorial + y) / n.factorial = z
  omega

end
end GraphCounts
