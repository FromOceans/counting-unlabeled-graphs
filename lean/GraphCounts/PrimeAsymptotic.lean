import GraphCounts.PrimeSubexp

/-! A discrete form of log(calls) = o(sqrt(n)/log(n)^k)
for every fixed k. It is uniform in the modulus. -/
namespace GraphCounts.BitLayer.OnePass.Cut

theorem cube_saving (n r : ℕ) (w : 4000 ≤ halfBits n)
    (u : (r+1)^3 ≤ 2*halfBits n+3) : r ≤ saving n := by
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 3)).mpr
  apply Nat.le_sqrt.mpr
  by_cases h : r ≤ 20
  · have z := Nat.mul_le_mul h h
    nlinarith
  · have z := Nat.mul_le_mul_right (r*r) (le_of_not_ge h)
    nlinarith

theorem budget_saving (n c k : ℕ) (w : 4000 ≤ halfBits n)
    (h : 2^(3*(7*(3+k)+28*c+5)) ≤ 2*halfBits n+3) :
    2*(14*(2*halfBits n+3)^3)*(c*(n.size+1)^k) ≤ 2^saving n := by
  obtain ⟨r,_,z,p⟩ := large_cube (28*c) (3+k) (2*halfBits n+3) h
  apply le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 2) (cube_saving n r w z))
  apply le_trans _ p.le
  have a : n.size+1 ≤ 2*halfBits n+3+1 := by unfold halfBits; omega
  have b : 2*halfBits n+3 ≤ 2*halfBits n+3+1 := by omega
  rw [pow_add]
  apply (Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left 14
    (Nat.pow_le_pow_left b 3))) (Nat.mul_le_mul_left c (Nat.pow_le_pow_left a k))).trans
  exact le_of_eq (by ring)

theorem scale_sqrt (n : ℕ) (w : 4000 ≤ halfBits n) : 2^(halfBits n) ≤ 2*n.sqrt := by
  have t : 2^(halfBits n - 1) ≤ n.sqrt := by
    rw [Nat.le_sqrt',← pow_mul,← Nat.lt_size]
    unfold halfBits at *
    omega
  have l : halfBits n = (halfBits n - 1)+1 := by omega
  conv_lhs => rw [l,pow_succ']
  exact Nat.mul_le_mul_left _ t

theorem limit_sqrt (n c k : ℕ) (w : 4000 ≤ halfBits n)
    (h : 2^(3*(7*(3+k)+28*c+5)) ≤ 2*halfBits n+3) :
    (limit (halfBits n) (saving n))^(c*(n.size+1)^k) ≤ 2^n.sqrt := by
  rw [limit,← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
  apply le_trans _ (scale_sqrt n w)
  have u : saving n ≤ halfBits n :=
    (Nat.div_le_self _ _).trans (Nat.sqrt_le_self _)
  have a := Nat.mul_le_mul_right (2^(halfBits n-saving n)) (budget_saving n c k w h)
  rw [← pow_add,Nat.add_sub_of_le u] at a
  exact le_trans (le_of_eq (by ring)) a

theorem below_partitions (c k : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ m : ℕ,
      (evaluate n m).2.size^(c*(n.size+1)^k) ≤ 2^n.sqrt ∧
      calls n m ^ (c*(n.size+1)^k) ≤ 2^n.sqrt := by
  let T := 2^(3*(7*(3+k)+28*c+5))
  refine ⟨2^(2*(4000+T)),?_⟩
  intro n hn m
  have t := Nat.lt_size.mpr hn
  have w : 4000+T ≤ halfBits n := by unfold halfBits; omega
  have v := limit_sqrt n c k ((Nat.le_add_right _ _).trans w) (by change T ≤ _; omega)
  obtain ⟨a,b⟩ := automatic_bound n m
  exact ⟨(Nat.pow_le_pow_left a _).trans v,(Nat.pow_le_pow_left b _).trans v⟩

end GraphCounts.BitLayer.OnePass.Cut
