import GraphCounts.ShortDecode
import GraphCounts.SlidingPascal

/-! A modular back substitution using one finite difference per
coefficient. All subtractions are modulo the working modulus. -/
namespace GraphCounts.BitLayer.Backsolve
open Finset

theorem difference {m D : ℕ} (hm : 0 < m) (c : ℕ → ℕ) (x i : ℕ) (b : i ≤ D) :
    diffSum (m-1) i (binEval c D) x ≡
      binEval (fun j => c (i+j)) (D-i) x [MOD m] := by
  induction i generalizing x with
  | zero => simp [diffSum,Nat.ModEq]
  | succ i ih =>
    have t := ih (x+1) (by omega)
    have u := ih x (by omega)
    rw [diffStep]
    apply (t.add (u.mul_left (m-1))).trans
    have e : D-i = D-(i+1)+1 := by omega
    rw [e,bin_step]
    have h (v w : ℕ) : v+w+(m-1)*v ≡ w [MOD m] := by
      rw [add_right_comm,← one_add_mul,show 1+(m-1) = m by omega]
      simp [Nat.ModEq]
    simp only [show (fun j => c (i+(j+1))) = (fun j => c (i+1+j)) from
      funext (fun j => by rw [show i+(j+1) = i+1+j by omega])]
    exact h _ _

def back (m x D t : ℕ) (f prev : ℕ → ℕ) :=
  minus m (diffSum (m-1) (D-t) f 0)
    (∑ j ∈ range t, x.choose (j+1) * prev j)

theorem back_ok {m x D t : ℕ} {f c prev : ℕ → ℕ} (hm : 0 < m) (ht : t ≤ D)
    (a : ∀ j ≤ D, f j ≡ binEval c D (x+j) [MOD m])
    (p : ∀ j < t, prev j = c (D+1-t+j) % m) :
    back m x D t f prev = c (D-t) % m := by
  have h : diffSum (m-1) (D-t) f 0 ≡ diffSum (m-1) (D-t) (binEval c D) x [MOD m] := by
    apply sum_cong
    intro i hi
    rw [zero_add,show x+(D-t)-i = x+(D-t-i) by omega]
    exact (a _ (by omega)).mul_left _
  have r := h.trans (difference hm c x _ (Nat.sub_le _ _))
  rw [show D-(D-t) = t by omega,binEval,sum_range_succ'] at r
  simp only [Nat.choose_zero_right,one_mul,Nat.add_zero] at r
  apply minus_ok hm
  apply r.trans
  refine Nat.ModEq.add ?_ (Nat.ModEq.refl _)
  apply sum_cong
  intro j hj
  rw [p j hj,show D-t+(j+1) = D+1-t+j by omega]
  exact (Nat.mod_modEq _ _).symm.mul_left _

end GraphCounts.BitLayer.Backsolve
