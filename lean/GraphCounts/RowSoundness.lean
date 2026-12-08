import GraphCounts.RowEvents

/-! Soundness of the row tests using the gcd matrix and total mass. -/
namespace GraphCounts.Decode.Row
open Finset Mark
variable {α β : Type}

theorem coprime_product_dvd (s : Finset α) (f : α → ℕ) (n : ℕ)
    (cop : ∀ i j, i ≠ j → Nat.Coprime (f i) (f j))
    (dv : ∀ i ∈ s, f i ∣ n) : (∏ i ∈ s, f i) ∣ n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi]
    have hc : Nat.Coprime (f i) (∏ j ∈ s, f j) :=
      Nat.Coprime.prod_right fun j hj => cop i j (fun e => hi (e.symm ▸ hj))
    exact hc.mul_dvd_of_dvd_of_dvd (dv i (mem_insert_self _ _))
      (ih (fun j hj => dv j (mem_insert_of_mem hj)))

variable [Fintype α] (p : ℕ × α → ℕ)
def segment (j : ℕ) (a : α) := p (j,a)

theorem hits_dvd (pr : ∀ z, (p z).Prime) (inj : Function.Injective p)
    (S : Finset ℕ) (size : β → ℕ) (b : β) :
    (∏ j ∈ S, ∏ a ∈ hitsAt univ size (segment p j) b, p (j,a)) ∣ size b := by
  apply coprime_product_dvd
  · intro i j ne
    apply Nat.Coprime.prod_left
    intro a _
    apply Nat.Coprime.prod_right
    intro c _
    exact (Nat.coprime_primes (pr _) (pr _)).mpr fun e => ne (congrArg Prod.fst (inj e))
  · intro j _
    apply coprime_product_dvd
    · intro a c ne
      exact (Nat.coprime_primes (pr _) (pr _)).mpr fun e => ne (congrArg Prod.snd (inj e))
    · exact fun a ha => (mem_filter.mp ha).2

noncomputable def measured (L : Finset β) (size : β → ℕ) (j : ℕ) :=
  G (univ.toList.map (segment p j)) (L.toList.map size) - Fintype.card α * L.card

theorem rows_of_scores [Nonempty α] (pr : ∀ z, (p z).Prime) (inj : Function.Injective p)
    (L : Finset β) (S : Finset ℕ) (size : β → ℕ) (lo hi : ℕ → ℕ)
    {B : ℕ} (hb : 1 < B)
    (pos : ∀ b ∈ L, 0 < size b)
    (low : ∀ j ∈ S, B^(2^j) ≤ lo j)
    (bounds : ∀ j ∈ S, ∀ a, lo j ≤ p (j,a) ∧ p (j,a) ≤ hi j)
    (gap : ∀ j ∈ S, L.card * (hi j - lo j) < lo j - 1)
    (test : ∀ j ∈ S, L.card * (lo j - 1) ≤ measured p L size j ∧
      measured p L size j ≤ L.card * (hi j - 1))
    (cap : ∑ b ∈ L, size b < B^(exponent S + 1))
    (mass : ∑ b ∈ L, size b < (L.card+1)*floorProduct lo S) :
    ∃ x : β → ℕ → α, ∀ b ∈ L, size b = code p S (x b) ∧
      ∀ j ∈ S, hitsAt univ size (segment p j) b = {x b j} := by
  apply valid_rows L S size p lo _ hb pos _ low
    (fun j hj a => (bounds j hj a).1) (fun b _ => hits_dvd p pr inj S size b) cap mass
  intro j hj
  have h := test j hj
  have hp : ∀ a ∈ univ, (segment p j a).Prime := fun a _ => pr (j,a)
  unfold measured at h
  rw [gcd_event L univ _ _ hp,card_univ,Nat.add_sub_cancel_left] at h
  have he := bounds j hj (Classical.arbitrary α)
  have hg := gap j hj
  apply (event_iff L univ _ _ hp (lo := lo j - 1) (hi := hi j - 1) _ _ _).mp h
  · intro a _
    unfold segment
    have := bounds j hj a
    omega
  · omega
  · rw [show hi j - 1 - (lo j - 1) = hi j - lo j by omega]
    exact hg

theorem mass_cap (S : Finset ℕ) (lo : ℕ → ℕ) {B c N : ℕ}
    (large : (c+1)*2^S.card ≤ B)
    (upper : ∀ j ∈ S, lo j ≤ 2*B^(2^j))
    (mass : N < (c+1)*floorProduct lo S) : N < B^(exponent S + 1) := by
  have h : floorProduct lo S ≤ ∏ j ∈ S, 2*B^(2^j) := prod_le_prod' upper
  rw [prod_mul_distrib,prod_const,prod_pow_eq_pow_sum] at h
  apply lt_of_lt_of_le mass
  apply (Nat.mul_le_mul_left _ h).trans
  rw [← mul_assoc,pow_succ, mul_comm _ B]
  exact Nat.mul_le_mul_right _ large

end GraphCounts.Decode.Row
