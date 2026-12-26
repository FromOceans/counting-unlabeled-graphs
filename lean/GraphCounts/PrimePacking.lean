import GraphCounts.PrimeFamily

/-! A finite lower certificate using many intervals of primes.
The two inequalities check abundance of parts and available weight. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset

theorem pack_subsets {T : Finset ℕ} {n p V : ℕ}
    (u : ∀ t ∈ T, 0 < t ∧ t ≤ V ∧ (word t).headD 0 < p)
    (v : (p+1)*(T.card*V) ≤ n) :
    2^T.card ≤ (smoothBags n p (p+1)).card := by
  rw [← card_powerset]
  apply card_le_card_of_injOn Finset.val
  · intro S h
    have a := mem_powerset.mp h
    apply (smooth_mem (Nat.succ_pos p)).mpr
    refine ⟨?_,fun t ht => ⟨(u _ (a ht)).1,(u _ (a ht)).2.2⟩⟩
    rw [sum_val]
    have b := sum_le_card_nsmul S id V (fun t ht => (u t (a ht)).2.1)
    rw [nsmul_eq_mul] at b
    exact (Nat.mul_le_mul_left _ (b.trans (Nat.mul_le_mul_right V (card_le_card a)))).trans v
  · exact fun _ _ _ _ h => Finset.val_inj.mp h

theorem family_lower (n modulus k m B L a : ℕ) (l : 0 < k)
    (z : 3 ≤ B+L) (v : 4*(B+m*L+L) ≤ 2^L)
    (s : lossFactor k m * 2^a ≤ demand k m B L)
    (w : 2^(B+m*L+L+2+a+ceilingBits k m B L) ≤ n) :
    2^(2^a) ≤ (evaluate n modulus).2.size ∧ 2^(2^a) < calls n modulus := by
  obtain ⟨T,h,u⟩ := smooth_family k m B L z v
  have y : 2^a ≤ T.card := Nat.le_of_mul_le_mul_left (s.trans h)
    (by unfold lossFactor; positivity)
  obtain ⟨R,r,e⟩ := exists_subset_card_eq y
  obtain ⟨p,g,q,b⟩ := Nat.exists_prime_lt_and_le_two_mul (2^(B+m*L+L)) (by positivity)
  have d : 5 ≤ p := by
    have t : 2^3 ≤ (2:ℕ)^(B+m*L+L) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have c : p+1 ≤ 2^(B+m*L+L+2) := by
    rw [pow_add]
    omega
  have f : (p+1)*(R.card*2^ceilingBits k m B L) ≤ n := by
    rw [e,← pow_add]
    apply (Nat.mul_le_mul_right _ c).trans
    rw [← pow_add,← add_assoc]
    exact w
  have j := pack_subsets (fun t ht => ⟨(u t (r ht)).1,(u t (r ht)).2.1,
    (u t (r ht)).2.2.trans_lt q⟩) f
  rw [e] at j
  exact ⟨j.trans (cache_lower n modulus g d),
    by have := calls_lower n modulus g d; omega⟩

def enough (k m B L a : ℕ) :=
  2*(k*m+1).size + 2*k*(2*k).size + a ≤
    2*k*((m+1).size-1) + floorBits k m B L

theorem sufficient_parts {k m B L a : ℕ} (h : enough k m B L a) :
    lossFactor k m * 2^a ≤ demand k m B L := by
  have x := Nat.pow_le_pow_right (by decide : 0 < 2) h
  rw [pow_add,pow_add,pow_add,Nat.mul_comm 2 (k*m+1).size,
    Nat.mul_comm (2*k) (2*k).size,Nat.mul_comm (2*k) ((m+1).size-1),
    pow_mul 2 (k*m+1).size 2,pow_mul 2 (2*k).size (2*k),
    pow_mul 2 ((m+1).size-1) (2*k)] at x
  have b : 2^((m+1).size-1) ≤ m+1 :=
    Nat.lt_size.mp (Nat.sub_lt (Nat.size_pos.mpr (Nat.succ_pos m)) (by decide))
  unfold lossFactor demand
  apply le_trans _ (x.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left b (2*k))))
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul
    (Nat.pow_le_pow_left (Nat.lt_size_self _).le _)
    (Nat.pow_le_pow_left (Nat.lt_size_self _).le _))

end GraphCounts.BitLayer.OnePass.Cut
