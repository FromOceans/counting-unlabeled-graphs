import GraphCounts.PrimeProjection
import Mathlib.Data.Nat.Totient

/-! The gcd matrix as a Gram matrix. We need the supporting-plane
inequality at the cycle list against a scaled two-length histogram. -/
namespace GraphCounts.BitLayer.Extremal
open Finset Decode

def mark (t x : ℕ) : ℕ := if t ∣ x then 1 else 0
def mult (t : ℕ) (L : List ℕ) : ℕ := (L.map (mark t)).sum

theorem gram {b x y : ℕ} (a : 0 < x) (v : x ≤ b) :
    (∑ t ∈ range (b+1), t.totient * (mark t x * mark t y)) = x.gcd y := by
  have g := Nat.gcd_pos_of_pos_left y a
  have r : (range (b+1)).filter (fun t => t ∣ x.gcd y) = (x.gcd y).divisors := by
    ext t
    rw [mem_filter,mem_range,Nat.mem_divisors]
    exact ⟨fun i => ⟨i.2,g.ne'⟩,fun i =>
      ⟨Nat.lt_succ_of_le ((Nat.le_of_dvd g i.1).trans ((Nat.gcd_le_left y a).trans v)),i.1⟩⟩
  conv_rhs => rw [← Nat.sum_totient (x.gcd y),← r,sum_filter]
  apply sum_congr rfl
  intro t _
  by_cases h : t ∣ x <;> by_cases i : t ∣ y <;> simp [mark,h,i,Nat.dvd_gcd_iff]

theorem gram_row {b x : ℕ} (a : 0 < x) (v : x ≤ b) (L : List ℕ) :
    (∑ t ∈ range (b+1), t.totient * (mark t x * mult t L)) = F x L := by
  induction L with
  | nil => simp [mult,F]
  | cons y L ih =>
    change _ = x.gcd y + F x L
    have step (t : ℕ) : mult t (y::L) = mark t y + mult t L := rfl
    simp only [step,mul_add,sum_add_distrib,gram a v,ih]

theorem gram_list {b : ℕ} (L R : List ℕ) (h : ∀ x ∈ R, 0 < x ∧ x ≤ b) :
    (∑ t ∈ range (b+1), t.totient * (mult t R * mult t L)) = G L R := by
  induction R with
  | nil => simp [mult,G,F]
  | cons y R ih =>
    obtain ⟨⟨a,v⟩,ht⟩ := List.forall_mem_cons.mp h
    have step (t : ℕ) : mult t (y::R) = mark t y + mult t R := rfl
    rw [G_cons]
    simp only [step,add_mul,mul_add,sum_add_distrib,gram_row a v,ih ht]

theorem tangent {b x y : ℕ} {L : List ℕ} (h : ∀ z ∈ L, 0 < z ∧ z ≤ b)
    (hx : 0 < x ∧ x ≤ b) (hy : 0 < y ∧ y ≤ b) (A B C : ℕ) :
    2*C*(A*F x L+B*F y L) ≤
      C^2*G L L + (A^2*x+2*A*B*x.gcd y+B^2*y) := by
  have t :
      2*C*(A*F x L+B*F y L) ≤ C^2*G L L +
        (A^2*x.gcd x+2*A*B*x.gcd y+B^2*y.gcd y) := by
    rw [← gram_row hx.1 hx.2,← gram_row hy.1 hy.2,← gram_list L L h,
      ← gram hx.1 hx.2,← gram hx.1 hx.2,← gram hy.1 hy.2]
    simp only [Finset.mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro i _
    have sq (a b : ℕ) : 2*a*b ≤ a^2+b^2 := by
      rcases le_total a b with e|e
      · obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le e
        nlinarith
      · obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le e
        nlinarith
    nlinarith only [Nat.mul_le_mul_left i.totient
      (sq (C*mult i L) (A*mark i x+B*mark i y))]
  simpa only [Nat.gcd_self] using t

end GraphCounts.BitLayer.Extremal
