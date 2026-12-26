import GraphCounts.PrimeHarmonic
import Mathlib.Analysis.SpecialFunctions.Exp

/-! A finite Euler product majorant for a moment of distinct
prime divisors. The weight can depend on the prime. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset
noncomputable section

def tilt (w : ℕ → ℕ) (S : Finset ℕ) (t : ℕ) :=
  ∏ p ∈ S, if p ∣ t then w p else 1

def mass (w : ℕ → ℕ) (S : Finset ℕ) (X : ℕ) : ℝ :=
  ∑ t ∈ Icc 1 X, (tilt w S t : ℝ)

def loadSum (w : ℕ → ℕ) (S : Finset ℕ) : ℝ := ∑ p ∈ S, (w p : ℝ)/p

variable {p X : ℕ} {S : Finset ℕ}

theorem tilt_mul (w : ℕ → ℕ) (g : Nat.Prime p) (u : p ∉ S)
    (s : ∀ q ∈ S, Nat.Prime q) (t : ℕ) : tilt w S (p*t) = tilt w S t := by
  apply prod_congr rfl
  intro q hq
  have c := (Nat.coprime_primes (s q hq) g).mpr (fun e => u (e ▸ hq))
  have h : q ∣ p*t ↔ q ∣ t := ⟨c.dvd_of_dvd_mul_left,fun h => dvd_mul_of_dvd_right h _⟩
  simp only [h]

theorem tilt_multiples (w : ℕ → ℕ) (g : Nat.Prime p) (u : p ∉ S)
    (s : ∀ q ∈ S, Nat.Prime q) (X : ℕ) :
    (∑ t ∈ (Icc 1 X).filter (p ∣ ·), (tilt w S t : ℝ)) = mass w S (X/p) := by
  have e : (Icc 1 X).filter (p ∣ ·) = (Icc 1 (X/p)).image (p * ·) := by
    ext t
    constructor
    · intro h
      obtain ⟨v,d⟩ := mem_filter.mp h
      obtain ⟨l,z⟩ := mem_Icc.mp v
      exact mem_image.mpr ⟨t/p,mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd l d) g.pos,
        Nat.div_le_div_right z⟩,Nat.mul_div_cancel' d⟩
    · intro h
      obtain ⟨i,a,rfl⟩ := mem_image.mp h
      obtain ⟨l,z⟩ := mem_Icc.mp a
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos g.pos l,
        (Nat.mul_le_mul_left p z).trans (Nat.mul_div_le X p)⟩,dvd_mul_right _ _⟩
  rw [e,sum_image (fun _ _ _ _ h => Nat.mul_left_cancel g.pos h)]
  exact sum_congr rfl fun i _ => congrArg Nat.cast (tilt_mul w g u s i)

theorem mass_step (w : ℕ → ℕ) (g : Nat.Prime p) (u : p ∉ S)
    (s : ∀ q ∈ S, Nat.Prime q) (X : ℕ) :
    mass w (insert p S) X ≤ mass w S X + w p * mass w S (X/p) := by
  rw [← tilt_multiples w g u s X,sum_filter,mul_sum,mass,mass,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  unfold tilt
  rw [prod_insert u]
  by_cases d : p ∣ i
  · simp [d]
    exact prod_nonneg fun _ _ => by split <;> positivity
  · simp [d]

theorem mass_le (w : ℕ → ℕ) (s : ∀ q ∈ S, Nat.Prime q) (X : ℕ) :
    mass w S X ≤ X * Real.exp (loadSum w S) := by
  induction S using Finset.induction_on generalizing X with
  | empty => simp [mass,tilt,loadSum]
  | @insert p S u ih =>
    have g := s p (mem_insert_self _ _)
    have a : ∀ q ∈ S, Nat.Prime q := fun q h => s q (mem_insert_of_mem h)
    apply (mass_step w g u a X).trans
    apply (add_le_add (ih a X) (mul_le_mul_of_nonneg_left (ih a (X/p))
      (Nat.cast_nonneg _))).trans
    have e : loadSum w (insert p S) = (w p : ℝ)/p + loadSum w S :=
      sum_insert u
    rw [e,Real.exp_add]
    have h := Nat.cast_div_le (α := ℝ) (m := X) (n := p)
    apply le_trans (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le) (Nat.cast_nonneg _)))
    apply le_trans _ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (Real.add_one_le_exp _) (Real.exp_pos _).le) (Nat.cast_nonneg _))
    exact le_of_eq (by ring)

end
end GraphCounts.BitLayer.OnePass.Cut
