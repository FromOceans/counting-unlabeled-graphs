import GraphCounts.QuarticDecode

/-! Predict the next low bits from a sliding window. We represent the
negative sign by m-1, so every operation is on natural numbers. -/
namespace GraphCounts.BitLayer
open Finset

def diffSum (r D : ℕ) (f : ℕ → ℕ) (x : ℕ) :=
  ∑ i ∈ range (D+1), r^i * D.choose i * f (x+D-i)

theorem diffStep (r D : ℕ) (f : ℕ → ℕ) (x : ℕ) :
    diffSum r (D+1) f x = diffSum r D f (x+1) + r * diffSum r D f x := by
  have e : (∑ i ∈ range (D+1), r^(i+1) * D.choose (i+1) * f (x+D-i)) + f (x+D+1)
      = diffSum r D f (x+1) := by
    have v : diffSum r D f (x+1) =
        ∑ i ∈ range (D+1+1), r^i * D.choose i * f (x+1+D-i) := by
      rw [sum_range_succ,Nat.choose_eq_zero_of_lt (Nat.lt_succ_self _)]
      simp [diffSum]
    rw [v,sum_range_succ' _ (D+1)]
    simp only [show x+1+D = x+D+1 by omega,Nat.add_sub_add_right,pow_zero,
      Nat.choose_zero_right,Nat.sub_zero,one_mul]
  rw [← e]
  unfold diffSum
  rw [sum_range_succ',mul_sum]
  simp only [← Nat.add_assoc,Nat.add_sub_add_right,pow_zero,Nat.choose_zero_right,Nat.sub_zero,one_mul]
  rw [add_right_comm _ (f (x+D+1)),← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro i hi
  rw [Nat.choose_succ_succ,pow_succ]
  ring

theorem annihilate {m : ℕ} (hm : 0 < m) (D : ℕ) (c : ℕ → ℕ) (x : ℕ) :
    diffSum (m-1) (D+1) (binEval c D) x ≡ 0 [MOD m] := by
  have cancel (v : ℕ) : v+(m-1)*v ≡ 0 [MOD m] := by
    rw [← one_add_mul,show 1 + (m-1) = m by omega]
    simp [Nat.ModEq]
  induction D generalizing c with
  | zero =>
    rw [diffStep]
    simpa [diffSum,binEval] using cancel (c 0)
  | succ D ih =>
    rw [diffStep,diffSum,diffSum,mul_sum,← sum_add_distrib]
    refine Nat.ModEq.trans ?_ (ih (fun i => c (i+1)))
    apply sum_cong
    intro i hi
    rw [show x+1+(D+1)-i = x+(D+1)-i+1 by omega,bin_step]
    generalize (m-1)^i * (D+1).choose i = z
    have t := cancel (binEval c (D+1) (x+(D+1)-i))
    have u := (t.add (Nat.ModEq.refl (binEval (fun i => c (i+1)) D (x+(D+1)-i)))).mul_left z
    rw [zero_add] at u
    convert u using 1
    ring

def predict (m D : ℕ) (last : ℕ → ℕ) :=
  minus m 0 (∑ i ∈ range (D+1), (m-1)^(i+1) * fastChoose (D+1) (i+1) * last i)

theorem predict_ok {m D x : ℕ} {c last : ℕ → ℕ} (hm : 0 < m)
    (h : ∀ i ≤ D, last i ≡ binEval c D (x+D-i) [MOD m]) :
    predict m D last = binEval c D (x+D+1)%m := by
  apply minus_ok hm
  have u := (annihilate hm D c x).symm
  rw [diffSum,sum_range_succ'] at u
  simp only [pow_zero,Nat.choose_zero_right,one_mul,Nat.sub_zero,← Nat.add_assoc,
    Nat.add_sub_add_right] at u
  refine u.trans (Nat.ModEq.add ?_ (Nat.ModEq.refl _))
  apply sum_cong
  intro i hi
  rw [fastChoose_eq]
  exact (h i (by omega)).symm.mul_left _

end GraphCounts.BitLayer
