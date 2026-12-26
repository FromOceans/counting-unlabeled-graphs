import GraphCounts.ShortSchedule

/-! A decoder for the shorter schedule of significant bits.
Its oracle is only required to agree on the stated finite set of orders. -/
namespace GraphCounts.BitLayer.Short
open Finset

def restored (o : ℕ → ℕ) (d : ℕ) :=
  liftRows (2*d) (offset d) (fun h j => o (sample d h j)) (width d)

def rowValue (o : ℕ → ℕ) (n d : ℕ) :=
  if d = 0 then 1 else 2^skip d * shortEval (atIdx (restored o d)) (2*d) n

def decode (o : ℕ → ℕ) (n : ℕ) :=
  (∑ d ∈ range (n+1), rowValue o n d * 2^(n.choose 2) / 2^(n*d)) / n.factorial

def required (n N : ℕ) := ∃ d h j, 1 ≤ d ∧ d ≤ n ∧ h < width d ∧ j ≤ 2*d ∧ N = sample d h j

theorem required_lt {n N : ℕ} (a : required n N) : N < start (n+1) := by
  obtain ⟨d,h,j,_,b,u,v,rfl⟩ := a
  exact (interval u v).2.trans_le (increasing.monotone (Nat.succ_le_succ b))

theorem restored_ok {o : ℕ → ℕ} {n d : ℕ} (h : ∀ N, required n N → o N = query N)
    (hd : 1 ≤ d) (a : d ≤ n) (i : ℕ) (b : i ≤ 2*d) :
    atIdx (restored o d) i = reduced d i := by
  refine lift_exact ?_ (reduced_bound hd) _ b
  intro r u j v
  exact (h _ ⟨d,r,j,hd,a,u,v,rfl⟩).trans (query_eq hd u v)

theorem row_ok {o : ℕ → ℕ} {n d : ℕ} (h : ∀ N, required n N → o N = query N)
    (a : d ≤ n) : rowValue o n d = normalized n d := by
  by_cases u : d = 0
  · subst d
    rw [rowValue,if_pos rfl,normalized_zero]
    have lo := count_lower 0
    have hi := count_upper 0
    simp at lo hi
    omega
  rw [rowValue,if_neg u,shortEval_eq,← eval_eq,binEval,binEval]
  congr 1
  apply sum_congr rfl
  intro i hi
  rw [restored_ok h (by omega) a i
    (Nat.le_of_lt_succ (mem_range.mp hi))]

theorem decode_ok {o : ℕ → ℕ} {n : ℕ} (h : ∀ N, required n N → o N = query N) :
    decode o n = a n := by
  have e : (∑ d ∈ range (n+1), rowValue o n d * 2^(n.choose 2) / 2^(n*d)) =
      n.factorial * a n := by
    rw [grouped]
    apply sum_congr rfl
    intro d hd
    rw [row_ok h (Nat.le_of_lt_succ (mem_range.mp hd)),scale_normalized,
      Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
  rw [decode,e,Nat.mul_div_cancel_left _ (Nat.factorial_pos _)]

def fromPrefix (n : ℕ) (v : Fin (start (n+1)) → Bool) :=
  decode (fun N => if h : N < start (n+1) then (v ⟨N,h⟩).toNat else 0) n

theorem short_recovery (n : ℕ) (v : Fin (start (n+1)) → Bool)
    (h : ∀ i, required n i.val → (v i).toNat = query i.val) :
    fromPrefix n v = a n := by
  apply decode_ok
  intro N u
  rw [dif_pos (required_lt u)]
  exact h _ u

end GraphCounts.BitLayer.Short
