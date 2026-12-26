import GraphCounts.FactoredBit

/-! Executable decoder for the degree d-1 quotient. All query
positions are fixed before the first reply. -/
namespace GraphCounts.BitLayer.Factored
open Finset

def required (n N : ℕ) :=
  ∃ d h j, 1 ≤ d ∧ d ≤ n ∧ h < rounds d ∧ j < d ∧ N = sample d h j

theorem required_lt {n N : ℕ} (a : required n N) : N < start (n+1) := by
  obtain ⟨d,h,j,_,b,u,v,rfl⟩ := a
  exact (interval u v).2.trans_le (increasing.monotone (Nat.succ_le_succ b))

def appendBit (n d h low observed : ℕ) :=
  low + 2^h * correct observed
    (bit (Nat.fast_choose n (d+1) * low) (shift n (d+1)+h))

theorem append_ok {d h j low observed : ℕ} (a : h < rounds d) (b : j < d)
    (e : low = binEval (quotient d) (d-1) (offset d h+j) % 2^h)
    (g : observed = query (sample d h j)) :
    appendBit (sample d h j) d h low observed =
      binEval (quotient d) (d-1) (offset d h+j) % 2^(h+1) := by
  rw [appendBit,← Nat.choose_eq_fast_choose,e,g,corrected a b,join_bit]

def lift (o : ℕ → ℕ) (d : ℕ) : ℕ → Array ℕ
  | 0 => #[]
  | h+1 =>
    let prev := atIdx (lift o d h)
    let data := rowOf d fun j =>
      let n := sample d h j
      let low := shortEval prev (d-1) (offset d h+j) % 2^h
      appendBit n d h low (o n)
    recover (2^(h+1)) (offset d h) (d-1) (atIdx data)

theorem lift_ok {o : ℕ → ℕ} {n d : ℕ} (hd : 1 ≤ d) (u : d ≤ n)
    (ok : ∀ N, required n N → o N = query N) (H : ℕ) (b : H ≤ rounds d) :
    ∀ i < d, atIdx (lift o d H) i = quotient d i % 2^H := by
  induction H with
  | zero => simp [lift,atIdx,Nat.mod_one]
  | succ h ih =>
    intro i hi
    rw [lift]
    refine recover_ok (Nat.two_pow_pos _) ?_ i (by omega)
    intro j hj
    have l : j < d := by omega
    have e : shortEval (atIdx (lift o d h)) (d-1) (offset d h+j) ≡
        binEval (quotient d) (d-1) (offset d h+j) [MOD 2^h] := by
      rw [shortEval_eq]
      apply sum_cong
      intro k hk
      rw [ih (by omega) k (by omega)]
      exact (Nat.mod_modEq _ _).mul_left _
    rw [read_row _ l]
    rw [append_ok b l e (ok _ ⟨d,h,j,hd,u,b,l,rfl⟩)]
    exact Nat.mod_modEq _ _

def rowValue (o : ℕ → ℕ) (n d : ℕ) :=
  if d = 0 then 1 else
    let v := lift o d (rounds d)
    2^skip d * ∑ i ∈ range d, Nat.fast_choose n (d+1+i) * project d i (atIdx v i)

def decode (o : ℕ → ℕ) (n : ℕ) :=
  (∑ d ∈ range (n+1), rowValue o n d * 2^(n.choose 2) / 2^(n*d)) / n.factorial

theorem row_ok {o : ℕ → ℕ} {n d : ℕ} (h : ∀ N, required n N → o N = query N)
    (a : d ≤ n) : rowValue o n d = normalized n d := by
  by_cases u : d = 0
  · subst d
    rw [rowValue,if_pos rfl,normalized_zero]
    have lo := count_lower 0
    have hi := count_upper 0
    simp at lo hi
    omega
  have hd : 1 ≤ d := by omega
  simp only [rowValue,if_neg u,← Short.eval_eq,split_eval hd,← Nat.choose_eq_fast_choose]
  congr 1
  apply sum_congr rfl
  intro i hi
  have v := mem_range.mp hi
  have w := lift_ok hd a h _ le_rfl i v
  rw [project_eq v (w ▸ Nat.mod_modEq _ _)]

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

theorem factored_recovery (n : ℕ) (v : Fin (start (n+1)) → Bool)
    (h : ∀ i, required n i.val → (v i).toNat = query i.val) :
    fromPrefix n v = a n := by
  apply decode_ok
  intro N u
  rw [dif_pos (required_lt u)]
  exact h _ u

end GraphCounts.BitLayer.Factored
