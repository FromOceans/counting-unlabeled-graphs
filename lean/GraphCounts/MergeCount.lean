import GraphCounts.TagScales
import GraphCounts.Unweight

/-! Centralizer normalization for tuples of prescribed cycle types. -/
namespace GraphCounts.Decode
open Finset Mark
noncomputable section
variable {k : ℕ} {p : ℕ → ℕ} {L : Fin k → List ℕ}

theorem tag_pos (w : GroupTags p L) {s : Finset ℕ} (hs : s ⊆ range k) :
    0 < tagProduct p s :=
  prod_pos fun i hi => (w.prime ⟨i,mem_range.mp (hs hi)⟩).pos

theorem group_pos (w : GroupTags p L) (i : Fin k) : 0 < groupScale p i :=
  tag_pos w (erase_subset _ _)

theorem no_collision (w : GroupTags p L) {i j : Fin k} (h : i ≠ j)
    {x : ℕ} (hx : x ∈ (groupAt p L i).cycles) : x ∉ (groupAt p L j).cycles := by
  intro hy
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
  obtain ⟨b,hb,he⟩ := List.mem_map.mp hy
  change groupScale p j * b = groupScale p i * a at he
  obtain ⟨hi,hj⟩ := split_scale p h
  rw [hi,hj,mul_assoc,mul_assoc] at he
  have hr : 0 < common p i j := tag_pos w ((erase_subset _ _).trans (erase_subset _ _))
  have eq := Nat.mul_left_cancel hr he
  have cop := (Nat.coprime_primes (w.prime i) (w.prime j)).mpr
    (fun e => h (w.distinct e))
  have hd := cop.dvd_of_dvd_mul_left (show p i ∣ p j*a from ⟨b,eq.symm⟩)
  exact (w.small i i a ha).not_ge (Nat.le_of_dvd (w.positive i a ha) hd)

theorem z_append {A B : List ℕ} (h : ∀ x ∈ A, x ∉ B) : z (A++B) = z A*z B := by
  induction A with
  | nil => simp [z]
  | cons x A ih =>
    obtain ⟨hx,ht⟩ := List.forall_mem_cons.mp h
    rw [List.cons_append,z,z,List.count_append,List.count_eq_zero_of_not_mem hx,
      add_zero,ih ht]; ring

def combined (p : ℕ → ℕ) (L : Fin k → List ℕ) (is : List (Fin k)) :=
  merged (is.map (groupAt p L))

theorem combined_pos (w : GroupTags p L) (is : List (Fin k)) :
    Positive (combined p L is : Shape) := by
  intro x hx
  obtain ⟨g,hg,hy⟩ := List.mem_flatMap.mp (show x ∈ merged (is.map (groupAt p L)) from hx)
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hg
  obtain ⟨y,hmem,rfl⟩ := List.mem_map.mp hy
  exact Nat.mul_pos (group_pos w i) (w.positive i y hmem)

theorem combined_z (w : GroupTags p L) (is : List (Fin k)) (hn : is.Nodup) :
    z (combined p L is) =
      (is.map (fun i => groupScale p i ^ (L i).length * z (L i))).prod := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    obtain ⟨hi,ht⟩ := List.nodup_cons.mp hn
    have dis (x) (hx : x ∈ (groupAt p L i).cycles) : x ∉ combined p L is := by
      intro hm
      obtain ⟨g,hg,hy⟩ := List.mem_flatMap.mp hm
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hg
      exact no_collision (i := i) (j := j) w (fun he => hi (he.symm ▸ hj)) hx hy
    change z ((groupAt p L i).cycles ++ combined p L is) = _
    rw [z_append dis,ih ht,List.map_cons,List.prod_cons]
    exact congrArg (· * _) (z_dilate _ _ (group_pos w i))

theorem class_list {A : List ℕ} (h : Positive (A : Shape)) :
    number (A : Shape) * z A = A.sum.factorial := by
  have hp : (A : Shape).toList.Perm A := Multiset.coe_eq_coe.mp (Multiset.coe_toList _)
  simpa only [z_perm hp,Multiset.sum_coe] using number_z h

theorem tuple_cross (w : GroupTags p L) (is : List (Fin k)) (hn : is.Nodup) :
    number (combined p L is : Shape) *
      (is.map (fun i => (L i).sum.factorial * groupScale p i ^ (L i).length)).prod =
      (combined p L is).sum.factorial *
      (is.map (fun i => number (L i : Shape))).prod := by
  rw [← class_list (combined_pos w is),mul_assoc]
  apply congrArg (number (combined p L is : Shape) * ·)
  rw [combined_z w is hn]
  clear hn
  induction is with
  | nil => simp
  | cons i is ih =>
    have hp : Positive (L i : Shape) := fun x hx => w.positive i x hx
    simp only [List.map_cons,List.prod_cons]
    rw [ih,← class_list hp]
    ring

theorem tuple_count (w : GroupTags p L) (is : List (Fin k)) (hn : is.Nodup) :
    number (combined p L is : Shape) *
      (is.map (fun i => (L i).sum.factorial * groupScale p i ^ (L i).length)).prod /
      (combined p L is).sum.factorial =
      (is.map (fun i => number (L i : Shape))).prod := by
  apply Nat.div_eq_of_eq_mul_right (Nat.factorial_pos _)
  exact tuple_cross w is hn

theorem origin_iff (w : GroupTags p L) (i j : Fin k) {x : ℕ}
    (hx : x ∈ (groupAt p L j).cycles) : p i ∣ x ↔ i ≠ j := by
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
  change p i ∣ groupScale p j * a ↔ _
  by_cases h : i = j
  · subst j
    have hc : (p i).Coprime (groupScale p i) := by
      unfold groupScale tagProduct
      apply Nat.Coprime.prod_right
      intro b hb
      obtain ⟨hne,hm⟩ := mem_erase.mp hb
      let b' : Fin k := ⟨b,mem_range.mp hm⟩
      exact (Nat.coprime_primes (w.prime i) (w.prime b')).mpr
        (fun he => hne (congrArg Fin.val (w.distinct he).symm))
    exact ⟨fun hd => False.elim ((w.small i i a ha).not_ge
      (Nat.le_of_dvd (w.positive i a ha) (hc.dvd_of_dvd_mul_left hd))),fun h => (h rfl).elim⟩
  · rw [(split_scale p h).2]
    exact iff_of_true (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) h

theorem recover_group (w : GroupTags p L) (is : List (Fin k)) (hn : is.Nodup) (i : Fin k) :
    (combined p L is).filter (fun x => decide (¬ p i ∣ x)) =
      if i ∈ is then (groupAt p L i).cycles else [] := by
  induction is with
  | nil => simp [combined,merged]
  | cons j is ih =>
    obtain ⟨hj,ht⟩ := List.nodup_cons.mp hn
    change ((groupAt p L j).cycles ++ combined p L is).filter _ = _
    rw [List.filter_append,ih ht]
    by_cases h : i = j
    · subst j
      have he : (groupAt p L i).cycles.filter (fun x => decide (¬ p i ∣ x)) = (groupAt p L i).cycles := by
        apply List.filter_eq_self.mpr
        intro x hx
        simp [origin_iff w i i hx]
      rw [he]; simp [hj]
    · have he : (groupAt p L j).cycles.filter (fun x => decide (¬ p i ∣ x)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro x hx
        simp [origin_iff w i j hx,h]
      rw [he]; simp [h]

theorem combined_injective {R : Fin k → List ℕ} (w : GroupTags p L) (v : GroupTags p R)
    (is : List (Fin k)) (hn : is.Nodup) (he : (combined p L is).Perm (combined p R is))
    (i : Fin k) (hi : i ∈ is) : (L i).Perm (R i) := by
  have hh := he.filter (fun x => decide (¬ p i ∣ x))
  rw [recover_group w is hn i,recover_group v is hn i,if_pos hi,if_pos hi] at hh
  apply Multiset.coe_eq_coe.mp
  apply Multiset.ext.mpr
  intro x
  rw [Multiset.coe_count,Multiset.coe_count]
  have hx := hh.count_eq (groupScale p i*x)
  change (dilate (groupScale p i) (L i)).count _ = (dilate (groupScale p i) (R i)).count _ at hx
  rwa [multiplicity _ _ _ (group_pos w i),multiplicity _ _ _ (group_pos w i)] at hx

end
end GraphCounts.Decode
