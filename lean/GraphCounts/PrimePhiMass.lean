import GraphCounts.PrimeHarmonic
import Mathlib.Analysis.SpecialFunctions.Exp

/-! A summable Euler majorant for the second moment of n/φ(n). -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset
noncomputable section

def primeAdd (p : ℕ) : ℝ := 6/p

def phiTilt (S : Finset ℕ) (t : ℕ) :=
  ∏ p ∈ S, if p ∣ t then (1 + primeAdd p) else 1

def phiMass (S : Finset ℕ) (X : ℕ) : ℝ :=
  ∑ t ∈ Icc 1 X, (phiTilt S t : ℝ)

def phiLoad (S : Finset ℕ) : ℝ := ∑ p ∈ S, (primeAdd p : ℝ)/p

variable {p X : ℕ} {S : Finset ℕ}

theorem phiTilt_mul (g : Nat.Prime p) (u : p ∉ S)
    (s : ∀ q ∈ S, Nat.Prime q) (t : ℕ) : phiTilt S (p*t) = phiTilt S t := by
  apply prod_congr rfl
  intro q hq
  have c := (Nat.coprime_primes (s q hq) g).mpr (fun e => u (e ▸ hq))
  have h : q ∣ p*t ↔ q ∣ t := ⟨c.dvd_of_dvd_mul_left,fun h => dvd_mul_of_dvd_right h _⟩
  simp only [h]

theorem phiTilt_multiples (g : Nat.Prime p) (u : p ∉ S)
    (s : ∀ q ∈ S, Nat.Prime q) (X : ℕ) :
    (∑ t ∈ (Icc 1 X).filter (p ∣ ·), (phiTilt S t : ℝ)) = phiMass S (X/p) := by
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
  exact sum_congr rfl fun i _ => phiTilt_mul g u s i

theorem phiMass_step (g : Nat.Prime p) (u : p ∉ S)
    (s : ∀ q ∈ S, Nat.Prime q) (X : ℕ) :
    phiMass (insert p S) X ≤ phiMass S X + primeAdd p * phiMass S (X/p) := by
  rw [← phiTilt_multiples g u s X,sum_filter,mul_sum,phiMass,phiMass,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  unfold phiTilt
  rw [prod_insert u]
  by_cases d : p ∣ i
  · simp only [if_pos d]; exact le_of_eq (by ring)
  · simp [d]

theorem phiMass_le (s : ∀ q ∈ S, Nat.Prime q) (X : ℕ) :
    phiMass S X ≤ X * Real.exp (phiLoad S) := by
  induction S using Finset.induction_on generalizing X with
  | empty => simp [phiMass,phiTilt,phiLoad]
  | @insert p S u ih =>
    have g := s p (mem_insert_self _ _)
    have a : ∀ q ∈ S, Nat.Prime q := fun q h => s q (mem_insert_of_mem h)
    apply (phiMass_step g u a X).trans
    apply (add_le_add (ih a X) (mul_le_mul_of_nonneg_left (ih a (X/p))
      (show 0 ≤ primeAdd p by unfold primeAdd; positivity))).trans
    have e : phiLoad (insert p S) = (primeAdd p : ℝ)/p + phiLoad S :=
      sum_insert u
    rw [e,Real.exp_add]
    have h := Nat.cast_div_le (α := ℝ) (m := X) (n := p)
    apply le_trans (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le) (show 0 ≤ primeAdd p by unfold primeAdd; positivity)))
    apply le_trans _ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (Real.add_one_le_exp _) (Real.exp_pos _).le) (Nat.cast_nonneg _))
    exact le_of_eq (by ring)


end
end GraphCounts.BitLayer.OnePass.Cut
