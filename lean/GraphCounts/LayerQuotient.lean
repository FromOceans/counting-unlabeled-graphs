import GraphCounts.BinomialShift

/-! Remove the known roots zero through d. The quotient is only
needed modulo a power of two. Its coefficients are defined by
congruences, without assuming divisibility by the odd factors. -/
namespace GraphCounts.BitLayer.Factored
open Finset

def rounds (d : ℕ) := Short.width d + d
def precision (d : ℕ) := rounds d + 5*(d+1)

theorem vanish {d i : ℕ} (a : 1 ≤ d) (b : i ≤ d) : coeff d i = 0 := by
  unfold coeff
  apply sum_eq_zero
  intro p hp
  have e := (mem_filter.mp (mem_filter.mp hp).1).2
  unfold deficit at e
  have u : 0 < i := by omega
  letI : Nonempty (Quotient (Relation.EqvGen.setoid (fun x y : Fin i => p x = y))) :=
    ⟨Quotient.mk _ ⟨0,u⟩⟩
  have g : 0 < Nat.card (Quotient (Relation.EqvGen.setoid (fun x y : Fin i => p x = y))) :=
    Nat.card_pos
  omega

theorem reduced_vanish {d i : ℕ} (a : 1 ≤ d) (b : i ≤ d) : Short.reduced d i = 0 := by
  simp [Short.reduced,vanish a b]

theorem split_eval {d : ℕ} (a : 1 ≤ d) (n : ℕ) :
    binEval (Short.reduced d) (2*d) n =
    ∑ i ∈ range d, n.choose (d+1+i) * Short.reduced d (d+1+i) := by
  rw [binEval,show 2*d+1 = d+1+d by omega,sum_range_add]
  have e : (∑ i ∈ range (d+1), n.choose i * Short.reduced d i) = 0 := by
    apply sum_eq_zero
    intro i hi
    rw [reduced_vanish a (Nat.le_of_lt_succ (mem_range.mp hi)),mul_zero]
  rw [e,zero_add]

theorem solution {d i : ℕ} (b : i < d) :
    ∃ t, (d+1+i).choose (d+1) * t ≡ 2^d * Short.reduced d (d+1+i) [MOD 2^precision d] := by
  have u : d+1 ≤ d+1+i := Nat.le_add_right _ _
  have v : 0 < d+1+i := by omega
  have m : 2^shift (d+1+i) (d+1) ≤ 2^d :=
    (shift_bound v u).trans ((show d+1+i ≤ 2*d by omega).trans (twice d))
  exact solve_choose v u ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp m) _ _

noncomputable def quotient (d i : ℕ) := if h : i < d then (solution h).choose else 0

theorem equation {d i : ℕ} (b : i < d) :
    (d+1+i).choose (d+1) * quotient d i ≡
      2^d * Short.reduced d (d+1+i) [MOD 2^precision d] := by
  rw [quotient,dif_pos b]
  exact (solution b).choose_spec

theorem product_eval {d n : ℕ} (a : 1 ≤ d) (l : 2*d ≤ n) :
    n.choose (d+1) * binEval (quotient d) (d-1) (n-(d+1)) ≡
      2^d * binEval (Short.reduced d) (2*d) n [MOD 2^precision d] := by
  rw [split_eval a,binEval,Nat.sub_add_cancel a,mul_sum,mul_sum]
  apply sum_cong
  intro i hi
  have e := Nat.choose_mul (show d+1+i ≤ n by omega) (Nat.le_add_right (d+1) i)
  rw [Nat.add_sub_cancel_left] at e
  rw [← Nat.mul_assoc,← e,Nat.mul_assoc,Nat.mul_left_comm (2^d)]
  exact (equation hi).mul_left _

def project (d i r : ℕ) :=
  (Nat.fast_choose (d+1+i) (d+1) * r % 2^rounds d) / 2^d

theorem project_eq {d i r : ℕ} (b : i < d)
    (a : r ≡ quotient d i [MOD 2^rounds d]) :
    project d i r = Short.reduced d (d+1+i) := by
  have e := (a.mul_left ((d+1+i).choose (d+1))).trans
    ((equation b).of_dvd (Nat.pow_dvd_pow 2 (Nat.le_add_right _ _)))
  have v : 2^d * Short.reduced d (d+1+i) < 2^rounds d := by
    rw [rounds,Nat.add_comm (Short.width d) d,pow_add]
    exact Nat.mul_lt_mul_of_pos_left (Short.reduced_bound (d := d) (by omega) (d+1+i) (by omega)) (Nat.two_pow_pos _)
  rw [project,← Nat.choose_eq_fast_choose,show _ % 2^rounds d = _ from e,
    Nat.mod_eq_of_lt v,Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)]

end GraphCounts.BitLayer.Factored
