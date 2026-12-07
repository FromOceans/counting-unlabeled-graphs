import GraphCounts.Cover

/-! Characterize the merged image on the prescribed vertex total by
the prime-mark score. This is an equivalence up to ordering of cycles. -/
namespace GraphCounts.Decode
open Finset
variable {k : ℕ} {p : ℕ → ℕ} {n : Fin k → ℕ}

theorem split_positive {M : List ℕ} (pos : ∀ x ∈ M, 0 < x) (adm : Admissible p M k)
    (pr : ∀ i ∈ range k, (p i).Prime) (i : Fin k) :
    ∀ y ∈ splitLists p M i, 0 < y := by
  intro y hy
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
  obtain ⟨hm,hn⟩ := List.mem_filter.mp hx
  obtain ⟨j,hj,hd⟩ := adm x hm
  have he := (hj i).mp (of_decide_eq_true hn)
  subst j
  have hp : 0 < groupScale p i := by
    unfold groupScale tagProduct
    exact prod_pos fun a ha => (pr a (mem_erase.mp ha).2).pos
  exact Nat.div_pos (Nat.le_of_dvd (pos x hm) hd) hp

theorem combined_covered (p : ℕ → ℕ) (L : Fin k → List ℕ) (is : List (Fin k))
    (x : ℕ) (hx : x ∈ combined p L is) : ∃ i : Fin k, groupScale p i ∣ x := by
  obtain ⟨g,hg,hy⟩ := List.mem_flatMap.mp hx
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hg
  obtain ⟨y,_,rfl⟩ := List.mem_map.mp hy
  exact ⟨i,dvd_mul_right _ _⟩

theorem score_image (pr : ∀ i ∈ range k, (p i).Prime)
    (inj : Set.InjOn p ↑(range k)) (is : List (Fin k)) (hn : is.Nodup)
    (ha : ∀ i, i ∈ is) (large : ∀ i : Fin k, (is.map n).sum < p i)
    (M : List ℕ) (pos : ∀ x ∈ M, 0 < x) (he : M.sum = mergedSize p n is) :
    coverageScore p k M.length (fun q => F q M) = M.length ↔
      ∃ L : Fin k → List ℕ, GroupTags p L ∧ (∀ i, (L i).sum = n i) ∧
        (combined p L is).Perm M := by
  have hp (i : Fin k) := pr i (mem_range.mpr i.isLt)
  have hi : Function.Injective (fun i : Fin k => p i) :=
    fun a b h => Fin.ext (inj (mem_range.mpr a.isLt) (mem_range.mpr b.isLt) h)
  have hs := total_lt_product is hp large
  have small (x) (hx : x ∈ M) : 0 < x ∧ x < tagProduct p (range k) :=
    ⟨pos x hx,lt_of_le_of_lt (List.single_le_sum (fun _ _ => Nat.zero_le _) x hx)
      (he.trans_lt hs)⟩
  rw [coverage_iff pr inj M small]
  constructor
  · intro cover
    have hc := coprime_scale hp hi
    have ad := admissible_of_cover M hc small cover
    have hsize := split_sizes M is hn ha hc hs he pos cover
    refine ⟨splitLists p M,⟨hp,hi,split_positive pos ad pr,?_⟩,hsize,
      reverse_merge M ad is hn ha⟩
    intro i j x hx
    have hx' := List.single_le_sum (fun _ _ => Nat.zero_le _) x hx
    rw [hsize] at hx'
    have hy : n i ≤ (is.map n).sum :=
      List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map.mpr ⟨i,ha i,rfl⟩)
    exact lt_of_le_of_lt (hx'.trans hy) (large j)
  · rintro ⟨L,_,_,h⟩ x hx
    exact combined_covered p L is x (h.mem_iff.mpr hx)

theorem group_cycles {M : List ℕ} (pr : ∀ i ∈ range k, (p i).Prime) (i : Fin k) :
    (splitLists p M i).length = readMiss (p i) M.length (F (p i) M) := by
  rw [read_miss (pr i (mem_range.mpr i.isLt)),splitLists,List.length_map]
  induction M with
  | nil => rfl
  | cons x M ih =>
    change _ = miss (p i) x + misses (p i) M
    simp only [decide_not] at ih; by_cases h : p i ∣ x <;> simp [h,miss,ih,add_comm]

end GraphCounts.Decode
