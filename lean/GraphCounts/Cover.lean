import GraphCounts.GroupSizes

/-! A direct coverage test using only the prime tags as marks.
Each cycle must miss a prime. Equality of the total number of misses
and the number of cycles forces exactly one miss per occurrence. -/
namespace GraphCounts.Decode
open Finset
variable {p : ℕ → ℕ} {k : ℕ}

def miss (q x : ℕ) := if q ∣ x then 0 else 1

def misses (q : ℕ) (L : List ℕ) := (L.map (miss q)).sum

def readMiss (q c f : ℕ) := (q*c-f)/(q-1)

theorem read_miss {q : ℕ} (hq : q.Prime) (L : List ℕ) :
    readMiss q L.length (F q L) = misses q L := by
  have he : F q L + (q-1)*misses q L = q*L.length := by
    induction L with
    | nil => simp [F,misses]
    | cons x L ih =>
      have hh : Nat.gcd q x + (q-1)*miss q x = q := by
        by_cases h : q ∣ x
        · simp [miss,h,Nat.gcd_eq_left h]
        · rw [(hq.coprime_iff_not_dvd.mpr h).gcd_eq_one,miss,if_neg h,mul_one]
          have := hq.two_le
          omega
      change Nat.gcd q x + F q L + (q-1)*(miss q x + misses q L) = _
      rw [List.length_cons,mul_add,Nat.mul_succ]
      omega
  unfold readMiss
  rw [← he,Nat.add_sub_cancel_left,Nat.mul_div_cancel_left _ (by have := hq.two_le; omega)]

theorem tags_divide (s : Finset ℕ) (hs : s ⊆ range k)
    (pr : ∀ i ∈ range k, (p i).Prime) (inj : Set.InjOn p ↑(range k))
    (x : ℕ) (hd : ∀ i ∈ s, p i ∣ x) : tagProduct p s ∣ x := by
  unfold tagProduct
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have h := hs (mem_insert_self i s)
    have ht : s ⊆ range k := fun _ hj => hs (mem_insert_of_mem hj)
    have hc : (p i).Coprime (∏ j ∈ s, p j) := by
      apply Nat.coprime_prod_right_iff.mpr
      intro j hj
      exact (Nat.coprime_primes (pr i h) (pr j (ht hj))).mpr
        (fun he => hi ((inj h (ht hj) he).symm ▸ hj))
    rw [prod_insert hi]
    exact hc.mul_dvd_of_dvd_of_dvd (hd _ (mem_insert_self _ _))
      (ih ht (fun j hj => hd j (mem_insert_of_mem hj)))

def absent (p : ℕ → ℕ) (k x : ℕ) := (range k).filter (fun i => ¬p i ∣ x)

theorem absent_pos (pr : ∀ i ∈ range k, (p i).Prime) (inj : Set.InjOn p ↑(range k))
    {x : ℕ} (hx : 0 < x) (hu : x < tagProduct p (range k)) :
    0 < (absent p k x).card := by
  apply card_pos.mpr
  by_contra h
  apply hu.not_ge
  apply Nat.le_of_dvd hx
  apply tags_divide _ (Subset.refl _) pr inj
  intro i hi
  by_contra hd
  exact h ⟨i,mem_filter.mpr ⟨hi,hd⟩⟩

theorem one_absent (pr : ∀ i ∈ range k, (p i).Prime) (inj : Set.InjOn p ↑(range k))
    {x : ℕ} (hx : 0 < x) (hu : x < tagProduct p (range k)) :
    (absent p k x).card = 1 ↔ ∃ i : Fin k, groupScale p i ∣ x := by
  constructor
  · intro h
    obtain ⟨i,he⟩ := card_eq_one.mp h
    have hi := (mem_filter.mp (show i ∈ absent p k x by rw [he]; simp)).1
    refine ⟨⟨i,mem_range.mp hi⟩,tags_divide _ (erase_subset _ _) pr inj x ?_⟩
    intro j hj
    obtain ⟨hn,hm⟩ := mem_erase.mp hj
    by_contra hd
    have hh : j ∈ absent p k x := mem_filter.mpr ⟨hm,hd⟩
    rw [he,mem_singleton] at hh
    exact hn hh
  · rintro ⟨i,hi⟩
    have hs : absent p k x ⊆ {i.val} := by
      intro j hj
      obtain ⟨hm,hn⟩ := mem_filter.mp hj
      rw [mem_singleton]
      by_contra h
      exact hn (dvd_trans (dvd_prod_of_mem p (mem_erase.mpr ⟨h,hm⟩)) hi)
    have := card_le_card hs
    rw [card_singleton] at this
    have := absent_pos pr inj hx hu
    omega

def coverageScore (p : ℕ → ℕ) (k c : ℕ) (f : ℕ → ℕ) :=
  ∑ i ∈ range k, readMiss (p i) c (f (p i))

theorem coverage_iff (pr : ∀ i ∈ range k, (p i).Prime) (inj : Set.InjOn p ↑(range k))
    (L : List ℕ) (small : ∀ x ∈ L, 0 < x ∧ x < tagProduct p (range k)) :
    coverageScore p k L.length (fun q => F q L) = L.length ↔
      ∀ x ∈ L, ∃ i : Fin k, groupScale p i ∣ x := by
  have eq (R : List ℕ) : coverageScore p k R.length (fun q => F q R) =
      ∑ i ∈ range k, misses (p i) R :=
    sum_congr rfl (fun i hi => read_miss (pr i hi) R)
  rw [eq]
  suffices hh : L.length ≤ ∑ i ∈ range k, misses (p i) L ∧
      ((∑ i ∈ range k, misses (p i) L) = L.length ↔
       ∀ x ∈ L, ∃ i : Fin k, groupScale p i ∣ x) from hh.2
  induction L with
  | nil => simp [misses]
  | cons x L ih =>
    obtain ⟨⟨hx,hu⟩,ht⟩ := List.forall_mem_cons.mp small
    obtain ⟨ha,hb⟩ := ih ht
    have he : (∑ i ∈ range k, miss (p i) x) = (absent p k x).card := by
      simpa [miss,absent,ite_not] using
        (sum_boole (R := ℕ) (fun i => ¬p i ∣ x) (range k))
    have step (q : ℕ) : misses q (x::L) = miss q x + misses q L := rfl
    simp only [step,sum_add_distrib,he,List.length_cons,List.forall_mem_cons,
      ← one_absent pr inj hx hu,← hb]
    have := absent_pos pr inj hx hu
    omega


theorem sizes_from_score {n : Fin k → ℕ} (pr : ∀ i ∈ range k, (p i).Prime)
    (inj : Set.InjOn p ↑(range k)) (is : List (Fin k)) (hn : is.Nodup)
    (ha : ∀ i, i ∈ is) (large : ∀ i : Fin k, (is.map n).sum < p i)
    (M : List ℕ) (pos : ∀ x ∈ M, 0 < x) (he : M.sum = mergedSize p n is)
    (score : coverageScore p k M.length (fun q => F q M) = M.length) :
    ∀ i : Fin k, (splitLists p M i).sum = n i := by
  have hp (i : Fin k) := pr i (mem_range.mpr i.isLt)
  have hi : Function.Injective (fun i : Fin k => p i) :=
    fun a b h => Fin.ext (inj (mem_range.mpr a.isLt) (mem_range.mpr b.isLt) h)
  have hs := total_lt_product is hp large
  apply split_sizes M is hn ha (coprime_scale hp hi) hs he pos
  apply (coverage_iff pr inj M _).mp score
  intro x hx
  exact ⟨pos x hx,lt_of_le_of_lt (List.single_le_sum (fun _ _ => Nat.zero_le _) x hx)
    (he.trans_lt hs)⟩

end GraphCounts.Decode
