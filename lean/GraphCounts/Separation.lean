import GraphCounts.Mixed

/-! Separation of products of tags in the manuscript's dyadic intervals.
A subset records the factors retained in one coefficient. -/
namespace GraphCounts.Decode
open Finset

def exponent (s : Finset ℕ) := ∑ i ∈ s, 2^i
def tagProduct (p : ℕ → ℕ) (s : Finset ℕ) := ∏ i ∈ s, p i

theorem exponent_lt {k : ℕ} {s : Finset ℕ} (hs : s ⊆ range k) : exponent s < 2^k := by
  have he : exponent (range k) + 1 = 2^k := by
    clear hs
    induction k with
    | zero => simp [exponent]
    | succ k ih =>
      unfold exponent at *
      rw [sum_range_succ,pow_succ]
      omega
  have h : exponent s ≤ exponent (range k) := sum_le_sum_of_subset hs
  omega

theorem exponent_unique {k : ℕ} {s t : Finset ℕ} (hs : s ⊆ range k) (ht : t ⊆ range k)
    (he : exponent s = exponent t) : s = t := by
  induction k generalizing s t with
  | zero =>
    simp at hs ht
    exact hs.trans ht.symm
  | succ k ih =>
    have sub (u : Finset ℕ) (hu : u ⊆ range (k+1)) : u.erase k ⊆ range k := by
      intro i hi
      obtain ⟨hne,hm⟩ := mem_erase.mp hi
      have := mem_range.mp (hu hm)
      exact mem_range.mpr (by omega)
    have split (u : Finset ℕ) :
        exponent u = exponent (u.erase k) + if k ∈ u then 2^k else 0 := by
      by_cases h : k ∈ u
      · rw [if_pos h]; exact (sum_erase_add _ _ h).symm
      · rw [if_neg h,erase_eq_of_notMem h,add_zero]
    have a := sub s hs
    have b := sub t ht
    have ha := exponent_lt a
    have hb := exponent_lt b
    rw [split s,split t] at he
    by_cases h : k ∈ s <;> by_cases g : k ∈ t <;> simp only [h,g,if_true,if_false] at he
    · have hh := ih a b (by omega)
      exact (insert_erase h).symm.trans ((congrArg (insert k) hh).trans (insert_erase g))
    · omega
    · omega
    · simpa [erase_eq_of_notMem h,erase_eq_of_notMem g] using ih a b (by omega)

structure TagWindow (p : ℕ → ℕ) (k B D : ℕ) : Prop where
  gap : (D+1)*2^k ≤ B
  bounds : ∀ i ∈ range k, B^(2^i) ≤ p i ∧ p i ≤ 2*B^(2^i)

variable {p : ℕ → ℕ} {k B D : ℕ}

theorem product_bounds (w : TagWindow p k B D) {s : Finset ℕ} (hs : s ⊆ range k) :
    B^exponent s ≤ tagProduct p s ∧ tagProduct p s ≤ 2^k * B^exponent s := by
  have hc := card_le_card hs
  rw [card_range] at hc
  unfold tagProduct exponent
  rw [← prod_pow_eq_pow_sum]
  constructor
  · exact prod_le_prod (fun _ _ => Nat.zero_le _) (fun i hi => (w.bounds i (hs hi)).1)
  · have hu := prod_le_prod (s := s) (f := p) (fun _ _ => Nat.zero_le _)
      (fun i hi => (w.bounds i (hs hi)).2)
    rw [prod_mul_distrib,prod_const] at hu
    exact hu.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hc))

theorem tag_gap (w : TagWindow p k B D) {s t : Finset ℕ}
    (hs : s ⊆ range k) (ht : t ⊆ range k) (h : exponent t < exponent s) :
    (D+1)*tagProduct p t ≤ tagProduct p s := by
  have hp : 0 < B := lt_of_lt_of_le (by positivity) w.gap
  calc
    _ ≤ (D+1)*(2^k * B^exponent t) := Nat.mul_le_mul_left _ (product_bounds w ht).2
    _ ≤ B * B^exponent t := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ w.gap
    _ = B^(exponent t+1) := (pow_succ' _ _).symm
    _ ≤ B^exponent s := Nat.pow_le_pow_right hp h
    _ ≤ _ := (product_bounds w hs).1

def tagged (p : ℕ → ℕ) (digit : Finset ℕ → ℕ) (s : Finset ℕ) :=
  (tagProduct p s,digit s)

theorem tagged_separated (w : TagWindow p k B D) (digit : Finset ℕ → ℕ)
    (xs : List (Finset ℕ)) (valid : ∀ s ∈ xs, s ⊆ range k ∧ digit s ≤ D)
    (order : xs.Pairwise (fun s t => exponent t < exponent s)) :
    separated D (xs.map (tagged p digit)) := by
  induction xs with
  | nil => trivial
  | cons s xs ih =>
    obtain ⟨⟨hs,hd⟩,hv⟩ := List.forall_mem_cons.mp valid
    obtain ⟨ho,ht⟩ := List.pairwise_cons.mp order
    have hp : 0 < B := lt_of_lt_of_le (by positivity) w.gap
    refine ⟨lt_of_lt_of_le (by positivity) (product_bounds w hs).1,hd,?_,ih hv ht⟩
    intro a ha
    obtain ⟨t,hm,rfl⟩ := List.mem_map.mp ha
    exact tag_gap w hs (hv t hm).1 (ho t hm)

theorem tagged_decode (w : TagWindow p k B D) (digit : Finset ℕ → ℕ)
    (xs : List (Finset ℕ)) (valid : ∀ s ∈ xs, s ⊆ range k ∧ digit s ≤ D)
    (order : xs.Pairwise (fun s t => exponent t < exponent s)) :
    readWeights (xs.map (tagProduct p)) (weighted (xs.map (tagged p digit))) = xs.map digit := by
  simpa [List.map_map,Function.comp_def,tagged] using
    greedy_correct _ (tagged_separated w digit xs valid order)

def sortKeys (xs : List (Finset ℕ)) :=
  xs.mergeSort (fun a b => decide (exponent b ≤ exponent a))

theorem sorted_decode (w : TagWindow p k B D) (digit : Finset ℕ → ℕ)
    (xs : List (Finset ℕ)) (valid : ∀ s ∈ xs, s ⊆ range k ∧ digit s ≤ D)
    (hn : xs.Nodup) :
    readWeights ((sortKeys xs).map (tagProduct p))
      (weighted ((sortKeys xs).map (tagged p digit))) = (sortKeys xs).map digit := by
  have hp : (sortKeys xs).Perm xs := List.mergeSort_perm _ _
  have hv := fun s (hs : s ∈ sortKeys xs) => valid s (hp.mem_iff.mp hs)
  apply tagged_decode w digit _ hv
  have ho := List.sorted_mergeSort (le := fun a b => decide (exponent b ≤ exponent a))
    (by simp only [decide_eq_true_eq]; intros; omega)
    (by simp only [Bool.or_eq_true,decide_eq_true_eq]; intros; omega) xs
  have hu := List.nodup_iff_pairwise_ne.mp (hp.nodup_iff.mpr hn)
  apply (hu.and ho).imp_of_mem
  intro a b ha hb h
  have he := of_decide_eq_true h.2
  exact lt_of_le_of_ne he (fun eq => h.1 (exponent_unique (hv a ha).1 (hv b hb).1 eq.symm))

end GraphCounts.Decode
