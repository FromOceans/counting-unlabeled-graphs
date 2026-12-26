import GraphCounts.PrimeResidueSaving

/-! A sharper criterion for simultaneous false positives. When the
product of the moduli exceeds n, every length is retained somewhere. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset Decode
open scoped Classical
noncomputable section


variable {n q d k : ℕ} {L : List ℕ} {P : Finset ℕ}

theorem retained_budget (u : OnMenu n L) (a : ∀ q ∈ P, passesKey n q L)
    (p : ∀ q ∈ P, q.Prime) (b : n < ∏ q ∈ P, q) :
    L.sum ≤ P.card*n := by
  have r (i : ℕ) (w : i ∈ Icc 1 n) :
      L.count i*i ≤ ∑ q ∈ P, residueKey q L i*i := by
    obtain ⟨q,h,z⟩ : ∃ q ∈ P, ¬ q ∣ i := by
      by_contra! z
      have t := prod_primes_dvd i (fun q y => (p q y).prime) z
      exact not_le_of_gt b ((Nat.le_of_dvd (mem_Icc.mp w).1 t).trans (mem_Icc.mp w).2)
    apply le_trans _ (single_le_sum (f := fun q => residueKey q L i*i)
      (fun _ _ => Nat.zero_le _) h)
    simp [residueKey,z]
  have g := sum_le_sum r
  rw [menu_mass u,sum_comm] at g
  apply g.trans
  exact sum_le_card_nsmul P _ n fun q h => key_mass (n := n) (q := q)
    ⟨residueKey q L,(a q h).2⟩

theorem few_simultaneous (u : OnMenu n L) (a : n ≠ L.sum) (v : 0 < k)
    (p : ∀ q ∈ P, q.Prime)
    (b : ∀ S ⊆ P, S.card = k+1 → k*n < ∏ q ∈ S, q) :
    (passed P n L).card ≤ k := by
  by_contra! h
  obtain ⟨S,c,e⟩ := exists_subset_card_eq (show k+1 ≤ (passed P n L).card from h)
  have d : S ⊆ P := c.trans (filter_subset _ _)
  have y (q) (w : q ∈ S) := (mem_filter.mp (c w)).2
  have t (q) (w : q ∈ S) := p q (d w)
  have g := b S d e
  have f : n ≤ k*n := Nat.le_mul_of_pos_left _ v
  have m := retained_budget u y t (f.trans_lt g)
  rw [e,add_mul,one_mul] at m
  have z : ∏ q ∈ S, q ∣ (n-L.sum)+(L.sum-n) := by
    apply prod_primes_dvd _ (fun q w => (t q w).prime)
    intro r w
    have l := residue_mod u (y r w)
    rcases le_total n L.sum with i|i
    · rw [Nat.sub_eq_zero_of_le i,zero_add]
      exact (Nat.modEq_iff_dvd' i).mp l
    · rw [Nat.sub_eq_zero_of_le i,add_zero]
      exact (Nat.modEq_iff_dvd' i).mp l.symm
  have := Nat.le_of_dvd (by omega) z
  omega

end
end GraphCounts.BitLayer.OnePass.Cut
