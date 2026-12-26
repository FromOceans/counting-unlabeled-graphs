import GraphCounts.PrimeNearGrid
import GraphCounts.PrimeGridSize

/-! A dyadic prime interval contains at most p-1 elements for
every p in the interval. This gives enough separation for free. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset Decode
open scoped Classical
noncomputable section

variable {k m W B : ℕ} {I : Axes k}

theorem prime_product_floor (f : Fin k → ℕ) (g : PrimeBox I W) (x : Vertex k) (h : x ∈ vertices I)
    (u : ∀ i, f i ≤ x i - 1) (D : Finset (Fin k)) :
    (∏ j ∈ D, f j) ≤ (∏ j ∈ D, x j).totient := by
  induction D using Finset.induction_on with
  | empty => simp
  | @insert i D hi ih =>
    have a := Fintype.mem_piFinset.mp h i
    have p := g.prime i _ a
    have c : (x i).Coprime (∏ j ∈ D, x j) := by
      apply Nat.Coprime.prod_right
      intro j hj
      have b := Fintype.mem_piFinset.mp h j
      apply (Nat.coprime_primes p (g.prime j _ b)).mpr
      intro e
      exact hi ((g.unique j i _ b (e ▸ a)) ▸ hj)
    rw [prod_insert hi,prod_insert hi,Nat.totient_mul c,Nat.totient_prime p]
    exact Nat.mul_le_mul (u i) ih

theorem prime_volume (g : PrimeBox I W) (x : Vertex k) (h : x ∈ vertices I)
    (u : ∀ i, (I i).card ≤ x i - 1) (D : Finset (Fin k)) :
    (∏ j ∈ D, (I j).card) ≤ (∏ j ∈ D, x j).totient := by
  exact prime_product_floor (fun i => (I i).card) g x h u D

theorem grid_separation (g : PrimeBox I W) (h : 9*m*axisSum I < (vertices I).card)
    (u : ∀ i, ∀ p ∈ I i, (I i).card ≤ p-1) :
    WideResidual I m m := by
  intro i x hx
  have c := prime_volume g x hx (fun j => u j _ (Fintype.mem_piFinset.mp hx j)) (univ.erase i)
  have a : (I i).card ≤ axisSum I := single_le_sum (f := fun j => (I j).card)
    (fun _ _ => Nat.zero_le _) (mem_univ i)
  have b := lt_of_le_of_lt (Nat.mul_le_mul_left (9*m) a) h
  rw [vertices,Fintype.card_piFinset,← mul_prod_erase _ _ (mem_univ i),mul_comm (9*m)] at b
  have t := Nat.lt_of_mul_lt_mul_left b
  unfold residualProd
  omega

theorem dyadic_separation (h : 9*m*axisSum (dyadicAxes k B) < (vertices (dyadicAxes k B)).card) :
    WideResidual (dyadicAxes k B) m m := by
  apply grid_separation (dyadic_box k B) h
  intro i p hp
  let U := 2^(2*(B+i.val))
  have y : dyadicAxes k B i ⊆ Ioc U (2*U) := by
    intro t ht
    obtain ⟨a,b,_⟩ := dyadic_mem ht
    rw [pow_succ'] at b
    exact mem_Ioc.mpr ⟨a,b⟩
  have z := card_le_card y
  rw [Nat.card_Ioc] at z
  have t : U < p := (dyadic_mem hp).1
  omega

end
end GraphCounts.BitLayer.OnePass.Cut
