import GraphCounts.ReverseMerge

/-! Recover every group size from the total on the merged vertex set. -/
namespace GraphCounts.Decode
open Finset
variable {k : ℕ} {p : ℕ → ℕ} {n : Fin k → ℕ}

theorem size_mod (p : ℕ → ℕ) (n : Fin k → ℕ) (i : Fin k)
    (is : List (Fin k)) (hn : is.Nodup) :
    mergedSize p n is ≡ (if i ∈ is then groupScale p i*n i else 0) [MOD p i] := by
  induction is with
  | nil => simp [mergedSize]; rfl
  | cons j is ih =>
    obtain ⟨hj,ht⟩ := List.nodup_cons.mp hn
    have hh := ih ht
    change groupScale p j*n j + mergedSize p n is ≡ _ [MOD p i]
    by_cases h : i = j
    · subst j
      rw [if_neg hj] at hh
      simpa using (Nat.ModEq.refl (groupScale p i*n i)).add hh
    · have hd : p i ∣ groupScale p j*n j := by
        rw [(split_scale p h).2]
        exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
      simpa [h] using (Nat.modEq_zero_iff_dvd.mpr hd).add hh

theorem size_lt_tag (i : Fin k) {is : List (Fin k)} (hi : i ∈ is)
    (hs : mergedSize p n is < tagProduct p (range k)) : n i < p i := by
  have hm : groupScale p i*n i ≤ mergedSize p n is :=
    List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map.mpr ⟨i,hi,rfl⟩)
  have he : groupScale p i*p i = tagProduct p (range k) :=
    prod_erase_mul _ p (mem_range.mpr i.isLt)
  by_contra! h
  exact hs.not_ge (he ▸ (Nat.mul_le_mul_left (groupScale p i) h).trans hm)

theorem sizes_unique {m : Fin k → ℕ} (is : List (Fin k)) (hn : is.Nodup)
    (ha : ∀ i, i ∈ is) (cop : ∀ i : Fin k, (p i).Coprime (groupScale p i))
    (hs : mergedSize p n is < tagProduct p (range k))
    (he : mergedSize p m is = mergedSize p n is) : m = n := by
  funext i
  have a := size_mod p m i is hn
  have b := size_mod p n i is hn
  rw [if_pos (ha i),he] at a
  rw [if_pos (ha i)] at b
  exact (Nat.ModEq.cancel_left_of_coprime (cop i) (a.symm.trans b)).eq_of_lt_of_lt
    (size_lt_tag i (ha i) (he.symm ▸ hs)) (size_lt_tag i (ha i) hs)

theorem split_sizes (M : List ℕ) (is : List (Fin k)) (hn : is.Nodup) (ha : ∀ i, i ∈ is)
    (cop : ∀ i : Fin k, (p i).Coprime (groupScale p i))
    (hs : mergedSize p n is < tagProduct p (range k))
    (he : M.sum = mergedSize p n is) (pos : ∀ x ∈ M, 0 < x)
    (cover : ∀ x ∈ M, ∃ i : Fin k, groupScale p i ∣ x) :
    ∀ i : Fin k, (splitLists p M i).sum = n i := by
  have small (x) (hx : x ∈ M) : 0 < x ∧ x < tagProduct p (range k) :=
    ⟨pos x hx,lt_of_le_of_lt (List.single_le_sum (fun _ _ => Nat.zero_le _) x hx)
      (he.trans_lt hs)⟩
  have perm := reverse_merge M (admissible_of_cover M cop small cover) is hn ha
  let L : Fin k → List ℕ := splitLists p M
  have aux (js : List (Fin k)) :
      (combined p L js).sum = mergedSize p (fun i => (L i).sum) js := by
    induction js with
    | nil => rfl
    | cons j js ih =>
      change (dilate (groupScale p j) (L j) ++ combined p L js).sum =
        groupScale p j * (L j).sum + mergedSize p (fun i => (L i).sum) js
      rw [List.sum_append,ih]
      congr 1
      generalize L j = A
      induction A with
      | nil => simp [dilate]
      | cons x A ih =>
        change groupScale p j*x + (dilate (groupScale p j) A).sum = _
        rw [ih,List.sum_cons,mul_add]
  exact fun i => congrFun (sizes_unique is hn ha cop hs
    ((aux is).symm.trans (perm.sum_eq.trans he))) i

theorem coprime_scale (pr : ∀ i : Fin k, (p i).Prime)
    (inj : Function.Injective (fun i : Fin k => p i)) (i : Fin k) :
    (p i).Coprime (groupScale p i) := by
  unfold groupScale tagProduct
  apply Nat.coprime_prod_right_iff.mpr
  intro j hj
  obtain ⟨hne,hm⟩ := mem_erase.mp hj
  let j' : Fin k := ⟨j,mem_range.mp hm⟩
  exact (Nat.coprime_primes (pr i) (pr j')).mpr
    (fun h => hne (congrArg Fin.val (inj h).symm))

theorem total_lt_product (is : List (Fin k)) (pr : ∀ i : Fin k, (p i).Prime)
    (large : ∀ i : Fin k, (is.map n).sum < p i) :
    mergedSize p n is < tagProduct p (range k) := by
  let r := (is.map n).sum + 1
  have hp : 0 < tagProduct p (range k) :=
    prod_pos fun j hj => (pr ⟨j,mem_range.mp hj⟩).pos
  have aux (js : List (Fin k)) :
      r * mergedSize p n js ≤ tagProduct p (range k) * (js.map n).sum := by
    induction js with
    | nil => simp [mergedSize]
    | cons j js ih =>
      change r*(groupScale p j*n j + mergedSize p n js) ≤ _
      rw [List.map_cons,List.sum_cons,mul_add,mul_add]
      apply Nat.add_le_add _ ih
      have he : p j * groupScale p j = tagProduct p (range k) :=
        mul_prod_erase _ p (mem_range.mpr j.isLt)
      rw [← mul_assoc,← he]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (large j))
  by_contra! h
  have he := (Nat.mul_le_mul_left r h).trans (aux is)
  unfold r at he
  nlinarith

end GraphCounts.Decode
