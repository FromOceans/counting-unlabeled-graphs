import GraphCounts.PrimeMaximum

/-! Bound the exceptional partitions whose part t has already paid
for two primes no smaller than its largest prime factor. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset

variable {n X p t : ℕ} {R T : Histogram}

theorem square_bin (a : 0 < t) (b : (word t).headD 0 < p+1) (u : 0 < p)
    (s : t ≤ X/(p*p)) : t ∈ deepBins X := by
  have h := (Nat.le_div_iff_mul_le (Nat.mul_pos u u)).mp s
  rw [Nat.mul_comm t,mul_assoc] at h
  have l := (Nat.le_mul_of_pos_left _ u).trans h
  have d : ∀ y, Nat.Prime y → y ∣ t → y ≤ p := by
    intro y g v
    exact le_of_not_gt fun z => below_head (word_valid t)
      ((Nat.le_of_lt_succ b).trans_lt z) g (by rw [word_prod a]; exact v)
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr
    (Nat.lt_succ_of_le ((Nat.le_mul_of_pos_left _ u).trans l)),a,?_⟩,?_⟩
  · intro y g v
    exact (Nat.mul_le_mul_right t (d _ g v)).trans l
  · intro y g v
    have e := d _ g v
    exact (Nat.mul_le_mul e (Nat.mul_le_mul_right t e)).trans h

noncomputable def squareKey (n p X : ℕ) (R : Histogram) :=
  (bigKey (X/(p*p)) (n/(p*p)) R.toList,
    fun t : ↥(deepBins X) => (⟨min n (R.toList.count t.val),by omega⟩ : Fin (n+1)))

theorem square_budget (u : 0 < p) (a : R ∈ smoothBags n (p+1) (p*p)) :
    R.toList.sum ≤ n/(p*p) ∧ R.toList.length ≤ n := by
  have v := Nat.mul_pos u u
  obtain ⟨s,h⟩ := (smooth_mem v).mp a
  have d : R.toList.sum ≤ n/(p*p) := by
    rw [Multiset.sum_toList,Nat.le_div_iff_mul_le v,Nat.mul_comm]
    exact s
  have l := Excess.sum_floor (L := R.toList) (b := 1)
    (fun i hi => (h i (Multiset.mem_toList.mp hi)).1)
  rw [mul_one] at l
  exact ⟨d,l.trans (d.trans (Nat.div_le_self _ _))⟩

theorem square_inj (u : 0 < p) (a : R ∈ smoothBags n (p+1) (p*p))
    (b : T ∈ smoothBags n (p+1) (p*p)) (e : squareKey n p X R = squareKey n p X T) : R = T := by
  obtain ⟨r,c⟩ := square_budget u a
  obtain ⟨s,d⟩ := square_budget u b
  rw [← Multiset.coe_toList R,← Multiset.coe_toList T,Multiset.coe_eq_coe,List.perm_iff_count]
  intro i
  by_cases l : X/(p*p) < i
  · have h := congrArg (List.count i) (big_eq r s (X := X/(p*p)) (congrArg Prod.fst e))
    have w : decide (X/(p*p) < i) = true := decide_eq_true l
    exact (List.count_filter (p := fun j => decide (X/(p*p) < j)) w).symm.trans
      (h.trans (List.count_filter w))
  by_cases y : i ∈ deepBins X
  · have t := congrArg Fin.val (congrFun (congrArg Prod.snd e) ⟨i,y⟩)
    simpa only [squareKey,min_eq_right ((List.count_le_length (a := i)).trans c),
      min_eq_right ((List.count_le_length (a := i)).trans d)] using t
  · have z {U : Histogram} (h : U ∈ smoothBags n (p+1) (p*p)) : i ∉ U.toList := by
      intro hi
      have v := ((smooth_mem (Nat.mul_pos u u)).mp h).2 _ (Multiset.mem_toList.mp hi)
      exact y (square_bin v.1 v.2 u (le_of_not_gt l))
    rw [List.count_eq_zero_of_not_mem (z a),List.count_eq_zero_of_not_mem (z b)]

def squareCost (n X : ℕ) := (n+2)^(n/(X+1)) * (n+1)^(deepBins X).card

theorem square_bound (n X : ℕ) (u : 0 < p) :
    (smoothBags n (p+1) (p*p)).card ≤ squareCost n X := by
  have e : Set.InjOn (squareKey n p X) (smoothBags n (p+1) (p*p)) :=
    fun _ a _ b => square_inj u a b
  rw [← card_image_of_injOn e]
  apply (card_le_univ _).trans
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_option,Fintype.card_fin,
    Fintype.card_fin,Fintype.card_fun,Fintype.card_coe,Fintype.card_fin,Nat.div_div_eq_div_mul]
  apply Nat.mul_le_mul_right
  apply (Nat.pow_le_pow_left (Nat.add_le_add_right
    (Nat.add_le_add_right (Nat.div_le_self n (p*p)) 1) 1) _).trans
  exact Nat.pow_le_pow_right (by omega) (Nat.div_le_div_left
    (Nat.lt_mul_div_succ X (Nat.mul_pos u u)) (Nat.succ_pos _))

end GraphCounts.BitLayer.OnePass.Cut
