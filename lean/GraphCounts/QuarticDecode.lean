import GraphCounts.OrderBit

/-! A total decoder using one prescribed bit of each scaled graph count.
Its oracle is only required to agree on the stated finite set of orders. -/
namespace GraphCounts.BitLayer
open Finset

def restored (o : ℕ → ℕ) (d : ℕ) :=
  liftRows (2*d) (origin d) (fun h j => o (order d h j)) (height d)

def rowValue (o : ℕ → ℕ) (n d : ℕ) :=
  if d = 0 then 1 else fastEval (cacheRow (2*d+1) (restored o d)) (2*d) n

def decode (o : ℕ → ℕ) (n : ℕ) :=
  (∑ d ∈ range (n+1), rowValue o n d * 2^(n.choose 2) / 2^(n*d)) / n.factorial

def required (n N : ℕ) := ∃ d h j, 1 ≤ d ∧ d ≤ n ∧ h < height d ∧ j ≤ 2*d ∧ N = order d h j

theorem required_lt {n N : ℕ} (a : required n N) : N < base (n+1) := by
  obtain ⟨d,h,j,_,b,u,v,rfl⟩ := a
  exact (before_next u v).trans_le (base_mono.monotone (Nat.succ_le_succ b))

theorem restored_ok {o : ℕ → ℕ} {n d : ℕ} (h : ∀ N, required n N → o N = probe N)
    (hd : 1 ≤ d) (a : d ≤ n) (i : ℕ) (b : i ≤ 2*d) :
    restored o d i = coeff d i := by
  refine lift_exact ?_ (coeff_bound hd) _ b
  intro r u j v
  exact (h _ ⟨d,r,j,hd,a,u,v,rfl⟩).trans (probe_eq hd u v)

theorem row_ok {o : ℕ → ℕ} {n d : ℕ} (h : ∀ N, required n N → o N = probe N)
    (a : d ≤ n) : rowValue o n d = normalized n d := by
  by_cases u : d = 0
  · subst d
    rw [rowValue,if_pos rfl,normalized_zero]
    have lo := count_lower 0
    have hi := count_upper 0
    simp at lo hi
    omega
  rw [rowValue,if_neg u,fastEval_eq,expansion]
  apply sum_congr rfl
  intro i hi
  rw [cacheRow_eq _ (mem_range.mp hi),restored_ok h (by omega) a i
    (Nat.le_of_lt_succ (mem_range.mp hi))]

theorem decode_ok {o : ℕ → ℕ} {n : ℕ} (h : ∀ N, required n N → o N = probe N) :
    decode o n = a n := by
  have e : (∑ d ∈ range (n+1), rowValue o n d * 2^(n.choose 2) / 2^(n*d)) =
      n.factorial * a n := by
    rw [grouped]
    apply sum_congr rfl
    intro d hd
    rw [row_ok h (Nat.le_of_lt_succ (mem_range.mp hd)),scale_normalized,
      Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
  rw [decode,e,Nat.mul_div_cancel_left _ (Nat.factorial_pos _)]

def fromPrefix (n : ℕ) (v : Fin (base (n+1)) → Bool) :=
  decode (fun N => if h : N < base (n+1) then (v ⟨N,h⟩).toNat else 0) n

theorem quartic_recovery (n : ℕ) (v : Fin (base (n+1)) → Bool)
    (h : ∀ i, required n i.val → (v i).toNat = probe i.val) :
    fromPrefix n v = a n := by
  apply decode_ok
  intro N u
  rw [dif_pos (required_lt u)]
  exact h _ u

end GraphCounts.BitLayer
