import GraphCounts.SparseCount

/-! Restoring the scale of a strip in the original natural number polynomial. -/
namespace GraphCounts.BitLayer.Sparse
open Finset
variable {D t u : ℕ} {x c : ℕ → ℕ}

def digits (D t u : ℕ) (c : ℕ → ℕ) : Vec D t := fun i => ↑(c i.val / 2^u)

def carry (D t u start : ℕ) (x : ℕ → ℕ) (i : ℕ) : RingAt t :=
  ↑(binEval (fun k => x k % 2^u) D (start+i) / 2^u)

theorem eval_digits (D t u N : ℕ) (c : ℕ → ℕ) :
    pascal D t N (digits D t u c) = ↑(binEval (fun k => c k / 2^u) D N) := by
  rw [binEval,← Fin.sum_univ_eq_sum_range,Nat.cast_sum]
  change (∑ i, (Nat.fast_choose N i.val : RingAt t) * digits D t u c i) = _
  apply sum_congr rfl
  intro i _
  rw [Nat.cast_mul,← Nat.choose_eq_fast_choose,digits]

theorem eval_split (D u N : ℕ) (c : ℕ → ℕ) :
    binEval c D N = binEval (fun k => c k % 2^u) D N +
      2^u * binEval (fun k => c k / 2^u) D N := by
  simp only [binEval,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [mul_left_comm (2^u),← mul_add,Nat.mod_add_div]

theorem carry_ok (start i : ℕ) (j : Fin t)
    (h : ∀ k ≤ D, x k % 2^u = c k % 2^u) :
    bit (rows D t start i (digits D t u c) + carry D t u start x i).val j.val =
      bit (binEval c D (start+i)) (u+j.val) := by
  have e : binEval (fun k => x k % 2^u) D (start+i) =
      binEval (fun k => c k % 2^u) D (start+i) := by
    apply sum_congr rfl
    intro k hk
    exact congrArg ((start+i).choose k * ·) (h k (Nat.le_of_lt_succ (mem_range.mp hk)))
  rw [rows,eval_digits,carry,e,← Nat.cast_add,ZMod.val_natCast,low_bit _ j.isLt,
    bit,bit,pow_add,← Nat.div_div_eq_div_mul,eval_split D u (start+i) c,
    Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),add_comm]

theorem initial (z : Fin (D+1) → ℕ) (hz : ∀ i, z i ≤ t)
    (h : ∀ i : Fin (D+1), x i.val % 2^(u+z i) = c i.val % 2^(u+z i)) :
    digits D t u c - digits D t u x ∈ span (diagonal t z) := by
  apply diagonal_mem
  intro i
  rw [← project_zero z i (hz i),map_sub,sub_eq_zero]
  change ZMod.castHom (Nat.pow_dvd_pow 2 (hz i)) (RingAt (z i)) (↑(c i.val / 2^u)) =
    ZMod.castHom (Nat.pow_dvd_pow 2 (hz i)) (RingAt (z i)) (↑(x i.val / 2^u))
  rw [map_natCast,map_natCast,ZMod.natCast_eq_natCast_iff]
  have e := congrArg (fun a => a / 2^u) (h i)
  simp only [pow_add,Nat.mod_mul_right_div_self] at e
  exact e.symm

end GraphCounts.BitLayer.Sparse
