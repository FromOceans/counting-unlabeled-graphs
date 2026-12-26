import GraphCounts.TaperSchedule

/-! Identify the exact bit of the scaled graph count that supplies
one mod-two equation at the current stage. -/
namespace GraphCounts.BitLayer.Taper
open Finset

theorem pad_skip (d : ℕ) : pad d ≤ skip d := by
  rw [skip,Nat.choose_succ_succ,Nat.choose_one_right]
  exact (pad_le d).trans (Nat.le_add_right _ _)

theorem scale (d N : ℕ) (hd : 1 ≤ d) :
    normalized N d = 2^(skip d - pad d) * evaluate d N (value d) := by
  rw [← Short.eval_eq,Factored.split_eval hd,evaluate,← Nat.choose_eq_fast_choose,
    mul_sum,mul_sum]
  apply sum_congr rfl
  intro i _
  unfold value col
  rw [mul_left_comm (N.choose _),← mul_assoc (2^(skip d-pad d)),← pow_add,Nat.sub_add_cancel (pad_skip d)]

theorem height_bound {d t r : ℕ} (a : t < d) (b : r < rounds d t) :
    beginAt d t+r < 4*d^2 + 7*d + 1 := by
  have e := duration d t
  have v : d.size ≤ d := Nat.size_le.mpr Nat.lt_two_pow_self
  have w : slope d ≤ 2*d+2 := by unfold slope; omega
  have f : finish d t ≤ 4*d^2+7*d+1 := by
    rw [finish,beginAt,if_neg (Nat.succ_ne_zero _),extra]
    nlinarith only [Nat.mul_le_mul_right d v,Nat.mul_le_mul w a,(pad_le d),Nat.zero_le d,
      Nat.zero_le (d^2)]
  omega

theorem limits {d t r j : ℕ} (b : r < rounds d t) (c : j < live d t) :
    64*(d+1)^2 ≤ sample d t r j ∧ sample d t r j+1 ≤ 2^(5*(d+1)) := by
  have := live_le d t
  have hd : 1 ≤ d := by omega
  obtain ⟨u,v⟩ := band (show t < d by omega) (interval b c)
  refine ⟨(Nat.le_add_right _ _).trans u,?_⟩
  have y : d+1 ≤ 2^d := Nat.lt_two_pow_self
  calc
    _ ≤ base (d+1) := (Nat.succ_le_of_lt v).trans (first_hi _)
    _ ≤ 64*(d+1)^4 := by
      unfold base
      obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show d ≠ 0 by omega)
      nlinarith [Nat.zero_le (d^3),Nat.zero_le (d^4)]
    _ ≤ 2^6*(2^d)^4 := Nat.mul_le_mul_left 64 (Nat.pow_le_pow_left y 4)
    _ ≤ _ := by
      rw [← Nat.pow_mul,← Nat.pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)

theorem observed {d t r j : ℕ} (b : r < rounds d t) (c : j < live d t) :
    let N := sample d t r j
    query N = bit (evaluate d N (value d)) (beginAt d t+r+Factored.shift N (col d t)) := by
  have := live_le d t
  obtain ⟨l,u⟩ := limits b c
  let N := sample d t r j
  have v : 2*d < N := by unfold N; nlinarith
  have s : Factored.shift N (col d t) ≤ 5*(d+1) := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    exact (Factored.shift_bound (by omega) (by unfold col; omega)).trans (Nat.le_of_succ_le u)
  have w : skip d - pad d + (beginAt d t+r+Factored.shift N (col d t)) < N := by
    have z := height_bound (by omega) b
    have g := two_choose (d+1)
    change 64*(d+1)^2 ≤ N at l
    unfold skip
    nlinarith [Nat.sub_le ((d+1).choose 2) (pad d)]
  have e := low_bit (N.factorial * GraphCounts.a N / 2^cut N d) w
  rw [sample_wide (by omega) l u,scale _ _ (by omega)] at e
  dsimp only
  rw [query,index_eq b c,position]
  unfold bit at e ⊢
  rw [pow_add 2 (skip d - pad d),Nat.mul_div_mul_left _ _ (Nat.two_pow_pos _),
    Nat.div_div_eq_div_mul,← pow_add,← pow_add] at e
  exact e.symm

def probe (d t r : ℕ) (x o : ℕ → ℕ) (j : ℕ) :=
  let N := sample d t r j
  Factored.correct (o N) (bit (evaluate d N x) (beginAt d t+r+Factored.shift N (col d t)))

theorem probe_ok {d t r j : ℕ} {o x : ℕ → ℕ} (b : r < rounds d t) (c : j < live d t)
    (ok : o (sample d t r j) = query (sample d t r j))
    (w : ∀ i < d, x i = cell d t (beginAt d t+r) i) :
    probe d t r x o j ≡ binEval (delta d t (beginAt d t+r)) (live d t-1) (offset d t r+j) [MOD 2] := by
  have a : t < d := by have := live_le d t; omega
  have l := (limits b c).1
  have g : 2*d ≤ block d t := by
    have z : 64*(d+1)^2 ≤ block d t :=
      (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
    nlinarith
  have e : offset d t r + j = sample d t r j - col d t := by unfold offset sample col; omega
  have f : evaluate d (sample d t r j) x = evaluate d (sample d t r j) (cell d t (beginAt d t+r)) :=
    sum_congr rfl (fun i hi => by rw [w i (mem_range.mp hi)])
  simp only [probe,ok,observed b c,f,e]
  have u : beginAt d t+r < finish d t := by have := (duration d t).2; omega
  rw [← shorter_eval a u]
  exact corrected_bit (forecast a (by nlinarith) _)

end GraphCounts.BitLayer.Taper
