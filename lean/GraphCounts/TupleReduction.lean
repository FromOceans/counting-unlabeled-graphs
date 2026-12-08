import GraphCounts.TupleFibers

/-! Pass from merged permutations to tuples without choosing an order on cycles. -/
namespace GraphCounts.Decode.Target
open Finset Mark Mark.Joint
variable {k B r : ℕ} {p : ℕ → ℕ} {n : Fin k → ℕ} {marks : List ℕ}
variable (u : Target k)

theorem realizes_perm {L R : Fin k → List ℕ} (h : ∀ i, (L i).Perm (R i))
    (hu : u.realizes L) : u.realizes R := by
  refine ⟨fun i => (h i).length_eq.symm.trans (hu.1 i),
    fun i => ((h i).count_eq 1).symm.trans (hu.2.1 i),?_⟩
  intro i j
  have hf (x) : F x (L j) = F x (R j) := ((h j).map (Nat.gcd x)).sum_eq
  rw [← hu.2.2 i j]
  unfold G
  simp only [hf]
  exact ((h i).symm.map _).sum_eq

theorem combined_perm {L R : Fin k → List ℕ} (h : ∀ i, (L i).Perm (R i))
    (is : List (Fin k)) : (combined p L is).Perm (combined p R is) := by
  induction is with
  | nil => exact .nil
  | cons i is ih => exact ((h i).map (groupScale p i * ·)).append ih

theorem family_tags (pr : ∀ i ∈ range k, (p i).Prime)
    (inj : Set.InjOn p ↑(range k)) (is : List (Fin k))
    (ha : ∀ i, i ∈ is) (large : ∀ i : Fin k, (is.map n).sum < p i)
    (R : Fin k → Shape) (hR : R ∈ u.families n) : GroupTags p (lists R) := by
  have hv := ((u.family_iff R).mp hR).1
  refine ⟨fun i => pr i (mem_range.mpr i.isLt),
    fun i j e => Fin.ext (inj (mem_range.mpr i.isLt) (mem_range.mpr j.isLt) e),
    fun i x hx => (hv i).1 x (Multiset.mem_toList.mp hx),?_⟩
  intro i j x hx
  have hs : (lists R i).sum = n i := by simp [lists,(hv i).2]
  have hx' := List.single_le_sum (fun _ _ => Nat.zero_le _) x hx
  rw [hs] at hx'
  have hy : n i ≤ (is.map n).sum :=
    List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map.mpr ⟨i,ha i,rfl⟩)
  exact lt_of_le_of_lt (hx'.trans hy) (large j)

theorem merged_eq (is : List (Fin k))
    (tags : ∀ R ∈ u.families n, GroupTags p (lists R)) :
    u.mergedClass p is n =
      selected (mergedSize p n is) ((u.families n).image (mergeShape p is)) := by
  classical
  ext q
  simp only [mergedClass,selected,mem_filter,mem_univ,true_and,mem_image]
  constructor
  · rintro ⟨L,w,hs,hm,hu⟩
    let R : Fin k → Shape := fun i => L i
    have h (i) : (lists R i).Perm (L i) := Multiset.coe_eq_coe.mp (Multiset.coe_toList _)
    refine ⟨R,(u.family_iff R).mpr ⟨fun i => ⟨fun x hx => w.positive i x hx,hs i⟩,
      u.realizes_perm (fun i => (h i).symm) hu⟩,?_⟩
    exact (Multiset.coe_eq_coe.mpr ((combined_perm (p := p) h is).trans hm)).trans
      (Multiset.coe_toList _)
  · rintro ⟨R,hR,e⟩
    obtain ⟨hv,hu⟩ := (u.family_iff R).mp hR
    exact ⟨lists R,tags R hR,fun i => by simp [lists,(hv i).2],
      Multiset.coe_eq_coe.mp (e.trans (Multiset.coe_toList _).symm),hu⟩

theorem normalize_merged (is : List (Fin k)) (hn : is.Nodup) (ha : ∀ i, i ∈ is)
    (tags : ∀ R ∈ u.families n, GroupTags p (lists R)) :
    (u.mergedClass p is n).card * normalization p n u.cycles is /
      (mergedSize p n is).factorial = (u.tuples n).card := by
  have sizes : ∀ R ∈ u.families n, ∀ i, R i ∈ types (n i) (u.cycles i) := by
    intro R hR i
    obtain ⟨hv,hu⟩ := (u.family_iff R).mp hR
    exact mem_types.mpr ⟨(hv i).1,(hv i).2,by simpa [lists] using hu.1 i⟩
  have valid : ∀ M ∈ (u.families n).image (mergeShape p is),
      Positive M ∧ M.sum = mergedSize p n is := by
    intro M hM
    obtain ⟨R,hR,rfl⟩ := mem_image.mp hM
    exact ⟨combined_pos (tags R hR) is,by
      rw [mergeShape,Multiset.sum_coe]
      exact merged_size R (fun i => (mem_types.mp (sizes R hR i)).2.1) p is⟩
  rw [u.merged_eq is tags,selected_card _ valid,joint_normalization _ is hn ha tags sizes,
    u.tuples_card]
  apply sum_congr rfl
  intro R _
  have he : is.toFinset = univ := by ext i; simp [ha]
  rw [← List.prod_toFinset _ hn,he]

/-- Recover the number of ordered permutation tuples with the given joint statistics. -/
def countTuples (p : ℕ → ℕ) (is : List (Fin k)) (n : Fin k → ℕ) (marks : List ℕ)
    (v : ↥(allQueries marks (mergedSize p n is)
      (2*(mergedSize p n is * mergedSize p n is)+1)) → ℕ) :=
  u.countMerged p is (mergedSize p n is) marks v * normalization p n u.cycles is /
    (mergedSize p n is).factorial

theorem countTuples_correct (pr : ∀ i ∈ range k, (p i).Prime)
    (inj : Set.InjOn p ↑(range k)) (is : List (Fin k)) (hn : is.Nodup)
    (ha : ∀ i, i ∈ is) (large : ∀ i : Fin k, (is.map n).sum < p i)
    (hw : TagWindow p k B (2*r^2)) (bound : ∀ i, n i ≤ r)
    (nd : marks.Nodup) (pos : ∀ d ∈ marks, 0 < d) (h1 : 1 ∈ marks) (h2 : 2 ∈ marks)
    (hp : ∀ i : Fin k, p i ∈ marks) (hd : ∀ i : Fin k, groupScale p i ∈ marks)
    (v : ↥(allQueries marks (mergedSize p n is)
      (2*(mergedSize p n is * mergedSize p n is)+1)) → ℕ) (hv : ∀ i, v i = a i.val) :
    u.countTuples p is n marks v = (u.tuples n).card := by
  rw [countTuples,u.countMerged_correct pr inj is hn ha large hw bound nd pos h1 h2 hp hd v hv]
  exact u.normalize_merged is hn ha (u.family_tags pr inj is ha large)

end GraphCounts.Decode.Target
