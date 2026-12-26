import GraphCounts.PrimeCPOdds

/-! The replication count is chosen after u and n. The size of the
alphabet depends only on u. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset Decode
open scoped Classical
noncomputable section


theorem replication_budget {W r u n : ℕ} (w : 0 < W) (a : 0 < r)
    (h : (6*W*r)^2 ≤ u) (l : u ≤ n) :
    ∃ q, q*(W*r^2) ≤ n ∧ 2*r+4*(n^2/u)+1 ≤ q^2*((r+1)*r) := by
  let V := W*r^2
  let q := n/V
  let e := n^2/u
  have p : 0 < V := by unfold V; positivity
  have v : V ≤ u := by
    unfold V
    apply le_trans _ h
    nlinarith only [Nat.mul_le_mul_right (r^2) (show W ≤ 36*W^2 by nlinarith)]
  have b : 0 < q := Nat.div_pos (v.trans l) p
  have y : n ≤ 2*q*V := by
    have := Nat.lt_mul_div_succ n p
    change n < V*(q+1) at this
    nlinarith [Nat.mul_le_mul_right V b]
  have z : 9*e ≤ q^2*r^2 := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < 4*W^2*r^2 by positivity)
    calc
      _ = (6*W*r)^2*e := by ring
      _ ≤ u*e := Nat.mul_le_mul_right _ h
      _ ≤ n^2 := Nat.mul_div_le _ _
      _ ≤ (2*q*V)^2 := Nat.pow_le_pow_left y _
      _ = _ := by unfold V; ring
  have t : r ≤ e := by
    have g : r ≤ V := (show r ≤ r^2 by nlinarith).trans (Nat.le_mul_of_pos_left _ w)
    exact (g.trans (v.trans l)).trans ((Nat.le_div_iff_mul_le (p.trans_le v)).mpr (by nlinarith))
  refine ⟨q,?_,?_⟩
  · rw [mul_comm]
    exact Nat.mul_div_le _ _
  · change 2*r+4*e+1 ≤ _
    nlinarith

theorem absorb_class {K a : ℕ} (p : 16 ≤ a) (h : 120*K+1 ≤ a) :
    5*(2*a)*(6*(K*(2*a)))+1 ≤ 2^a := by
  have f (x : ℕ) (l : 16 ≤ x) : x^3 ≤ 2^x := by
    induction x,l using Nat.le_induction with
    | base => decide
    | succ x y ih =>
      rw [pow_succ 2 x]
      nlinarith [Nat.mul_le_mul_left (x*x) y,Nat.mul_le_mul_left x y]
  apply le_trans _ (f a p)
  nlinarith [Nat.mul_le_mul_right (a*a) h]

end
end GraphCounts.BitLayer.OnePass.Cut
