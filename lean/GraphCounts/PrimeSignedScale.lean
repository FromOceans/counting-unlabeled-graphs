import GraphCounts.PrimeSignedCut

/-! With prescribed zeros, the logarithm of signed product complexity
is of order log n + sqrt u. Nonnegative products need one term for
each partition regardless of precision. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset Decode
open scoped Classical
noncomputable section


theorem masked_signed_lower :
    ∃ A N : ℕ, 0 < A ∧ ∀ u n : ℕ, N ≤ u → u ≤ n →
      ∀ {s : ℕ} (f : Fin s → ℕ → ℕ → ℚ), MaskedProducts n (n^2/u) f →
        n*2^(u.sqrt/A) ≤ s := by
  obtain ⟨K,l,h⟩ := odd_supply
  let W := 120*K
  let A := 24*W
  have w : 0 < W := by unfold W; omega
  have p : 0 < A := by unfold A; omega
  refine ⟨A,((120*(9*K)+16)*A)^2,p,?_⟩
  intro u n b t s f rep
  let a := u.sqrt/A
  have y : 120*(9*K)+16 ≤ a := (Nat.le_div_iff_mul_le p).mpr (Nat.le_sqrt'.mpr b)
  have z : (6*W*(2*a))^2 ≤ u/4 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr
    rw [show (6*W*(2*a))^2*4 = (A*a)^2 by unfold A; ring]
    exact Nat.le_sqrt'.mp (Nat.mul_div_le _ _)
  have a0 : 0 < a := by omega
  have v : 0 < u/4 := lt_of_lt_of_le (by positivity) z
  obtain ⟨q,g,j⟩ := replication_budget w (by omega) z (show u/4 ≤ n-n/2 by omega)
  obtain ⟨T,i,d⟩ := h (2*a) (by omega)
  have c : 2*q*(T.card*(2*(6*(K*(2*a))))) ≤ n-n/2 := by
    rw [d]
    apply le_trans _ g
    exact le_of_eq (by unfold W; ring)
  have x := signed_obstruction i d.ge c j v (Nat.mul_div_le u 4) rep
  have m : 4*(T.card*(2*(6*(K*(2*a))))+1) ≤ 2^a := by
    rw [d]
    apply le_trans _ (absorb_class (K := 9*K) (by omega) (by omega))
    nlinarith [Nat.mul_le_mul (show 1 ≤ K by omega)
      (show 1 ≤ a*a by nlinarith)]
  rw [two_mul,pow_add,← mul_assoc,mul_comm 4 s,mul_assoc s] at x
  rw [two_mul a] at m
  exact Nat.le_of_mul_le_mul_right (x.trans (Nat.mul_le_mul_left _ m)) (by positivity)

theorem signed_width :
    ∃ A B N : ℕ, 0 < A ∧ ∀ u n : ℕ, N ≤ u → u ≤ n →
      (∃ s ≤ 2^(B*u.sqrt)*(n^2+1), ∃ f : Fin s → ℕ → ℕ → ℚ, MaskedProducts n (n^2/u) f) ∧
      (∀ {s : ℕ} (f : Fin s → ℕ → ℕ → ℚ), MaskedProducts n (n^2/u) f →
        n*2^(u.sqrt/A) ≤ s) := by
  obtain ⟨A,J,a,l⟩ := masked_signed_lower
  obtain ⟨B,K,b⟩ := masked_signed_upper
  exact ⟨A,B,max J K,a,fun u n h t => ⟨b u n (by omega) t,l u n (by omega) t⟩⟩

end
end GraphCounts.BitLayer.OnePass.Cut
