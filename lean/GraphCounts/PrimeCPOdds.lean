import GraphCounts.PrimeCPBound
import GraphCounts.PrimePhiAverage

/-! The mean square estimate supplies a linear number of odd
letters with totients bounded below by a fixed fraction of their size. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset Decode
open scoped Classical
noncomputable section

open Real

theorem odd_supply :
    ∃ K : ℕ, 5 ≤ K ∧ ∀ r : ℕ, 0 < r → ∃ T, GoodLetters T (6*(K*r)) r ∧ T.card = 5*r := by
  obtain ⟨K,h⟩ := exists_nat_ge (6*exp 6 + 5)
  have l : (5:ℝ) ≤ K := by linarith [exp_pos 6]
  have p : 5 ≤ K := by exact_mod_cast l
  refine ⟨K,p,?_⟩
  intro r a
  let M := K*r
  let V := (range (2*M)).image (fun j => 2*(M+j)+1)
  have b (i : ℕ) (u : i ∈ V) : 2*M < i ∧ i ≤ 6*M ∧ Nat.Coprime 2 i := by
    obtain ⟨j,v,rfl⟩ := mem_image.mp u
    rw [mem_range] at v
    rw [Nat.coprime_two_left,Nat.odd_iff]
    omega
  have c : V.card = 2*M := by
    unfold V
    rw [card_image_of_injOn,card_range]
    intro i _ j _ v
    dsimp at v
    omega
  let D := V.filter (fun i => i.totient < r)
  have sub : D ⊆ Icc 1 (6*M) := by
    intro i hi
    obtain ⟨t,f,_⟩ := b i (mem_filter.mp hi).1
    exact mem_Icc.mpr ⟨by omega,f⟩
  have k0 : 0 < K := by omega
  have u : (D.card:ℝ)*(2*K : ℝ)^2 ≤ (6*M:ℝ)*exp 6 := by
    have y := phi_average (6*M)
    push_cast at y
    apply le_trans _ y
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => sq_nonneg _))
    rw [← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro i hi
    obtain ⟨t,g⟩ := mem_filter.mp hi
    have f := (b i t).1
    have z := Nat.totient_pos.mpr (show 0 < i by omega)
    apply pow_le_pow_left₀ (by positivity)
    rw [le_div_iff₀ (by positivity)]
    have j : 2*K*i.totient ≤ i := by unfold M at f; nlinarith
    exact_mod_cast j
  have y : D.card ≤ M := by
    by_contra! v
    have j : (M:ℝ) < D.card := by exact_mod_cast v
    have m : 0 < M := Nat.mul_pos k0 a
    have t : (6*M:ℝ)*exp 6 < M*(2*K:ℝ)^2 := by
      have w : 6*exp 6 < (2*K:ℝ)^2 := by nlinarith
      nlinarith only [mul_lt_mul_of_pos_left w (show (0:ℝ) < M by positivity)]
    exact (not_lt_of_ge u) (t.trans (mul_lt_mul_of_pos_right j (by positivity)))
  have g : 5*r ≤ (V \ D).card := by
    rw [card_sdiff_of_subset (filter_subset _ _),c]
    have := Nat.mul_le_mul_right r p
    change 5*r ≤ 2*M - D.card
    unfold M at *
    omega
  obtain ⟨T,w,t⟩ := exists_subset_card_eq g
  refine ⟨T,?_,t⟩
  intro i hi
  obtain ⟨j,z⟩ := mem_sdiff.mp (w hi)
  obtain ⟨d,e,k⟩ := b i j
  exact ⟨by omega,e,k,le_of_not_gt fun v => z (mem_filter.mpr ⟨j,v⟩)⟩

end
end GraphCounts.BitLayer.OnePass.Cut
