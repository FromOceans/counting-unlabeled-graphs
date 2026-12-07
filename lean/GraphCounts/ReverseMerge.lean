import GraphCounts.JointClass

namespace GraphCounts.Decode
variable {k : ℕ} {p : ℕ → ℕ}

def splitLists (p : ℕ → ℕ) (M : List ℕ) (i : Fin k) :=
  (M.filter (fun x => decide (¬ p i ∣ x))).map (fun x => x / groupScale p i)

def Admissible (p : ℕ → ℕ) (M : List ℕ) (k : ℕ) :=
  ∀ x ∈ M, ∃ i : Fin k, (∀ j : Fin k, ¬ p j ∣ x ↔ j = i) ∧ groupScale p i ∣ x

theorem split_roundtrip {L : Fin k → List ℕ} (w : GroupTags p L)
    (is : List (Fin k)) (hn : is.Nodup) (i : Fin k) (hi : i ∈ is) :
    splitLists p (combined p L is) i = L i := by
  rw [splitLists,recover_group w is hn i,if_pos hi]
  simp [GroupData.cycles,groupAt,dilate,List.map_map,Function.comp_def,
    Nat.mul_div_cancel_left _ (group_pos w i)]

theorem insert_cycle (p : ℕ → ℕ) (M : List ℕ) (x : ℕ) (i : Fin k)
    (key : ∀ j : Fin k, ¬ p j ∣ x ↔ j = i) (hd : groupScale p i ∣ x)
    (is : List (Fin k)) (hn : is.Nodup) :
    (combined p (splitLists p (x::M)) is).Perm
      (if i ∈ is then x :: combined p (splitLists p M) is else combined p (splitLists p M) is) := by
  induction is with
  | nil => simp [combined,merged]
  | cons j is ih =>
    obtain ⟨hj,ht⟩ := List.nodup_cons.mp hn
    have step : (groupAt p (splitLists p (x::M)) j).cycles =
        if j = i then x :: (groupAt p (splitLists p M) j).cycles
        else (groupAt p (splitLists p M) j).cycles := by
      by_cases h : j = i
      · subst j
        simp [GroupData.cycles,groupAt,splitLists,dilate,(key i).mpr rfl,Nat.mul_div_cancel' hd]
      · have hv : p j ∣ x := by by_contra hne; exact h ((key j).mp hne)
        simp [GroupData.cycles,groupAt,splitLists,h,hv]
    have eq (L : Fin k → List ℕ) :
        combined p L (j::is) = (groupAt p L j).cycles ++ combined p L is := rfl
    rw [eq,eq,step]
    have hh := ih ht
    by_cases h : j = i
    · subst j
      rw [if_neg hj] at hh
      simp only [if_true,List.mem_cons,true_or,List.cons_append]
      exact (hh.append_left _).cons _
    · rw [if_neg h]
      by_cases hi : i ∈ is
      · rw [if_pos hi] at hh
        rw [if_pos (List.mem_cons_of_mem _ hi)]
        exact (hh.append_left _).trans List.perm_middle
      · rw [if_neg hi] at hh
        rw [if_neg (by simp [hi,Ne.symm h])]
        exact hh.append_left _

theorem reverse_merge (M : List ℕ) (h : Admissible p M k) (is : List (Fin k))
    (hn : is.Nodup) (ha : ∀ i, i ∈ is) :
    (combined p (splitLists p M) is).Perm M := by
  induction M with
  | nil =>
    clear hn ha h
    induction is with
    | nil => exact .nil
    | cons i is ih =>
      change ((groupAt p (splitLists p []) i).cycles ++ combined p (splitLists p []) is).Perm []
      exact ih
  | cons x M ih =>
    obtain ⟨⟨i,key,hd⟩,ht⟩ := List.forall_mem_cons.mp h
    have hh := insert_cycle p M x i key hd is hn
    rw [if_pos (ha i)] at hh
    exact hh.trans ((ih ht).cons x)

open Finset in
theorem admissible_of_cover (M : List ℕ)
    (cop : ∀ i : Fin k, (p i).Coprime (groupScale p i))
    (small : ∀ x ∈ M, 0 < x ∧ x < tagProduct p (range k))
    (cover : ∀ x ∈ M, ∃ i : Fin k, groupScale p i ∣ x) : Admissible p M k := by
  intro x hx
  obtain ⟨i,hi⟩ := cover x hx
  obtain ⟨hp,hl⟩ := small x hx
  have hn : ¬p i ∣ x := by
    obtain ⟨q,hq⟩ := hi
    intro hd
    have he : p i * groupScale p i = tagProduct p (range k) :=
      mul_prod_erase _ p (mem_range.mpr i.isLt)
    have hu : p i ∣ q := (cop i).dvd_of_dvd_mul_left (hq ▸ hd)
    apply hl.not_ge
    apply Nat.le_of_dvd hp
    rw [← he,hq,mul_comm (p i)]
    exact Nat.mul_dvd_mul_left _ hu
  refine ⟨i,fun j => ⟨fun hnot => ?_,fun h => h.symm ▸ hn⟩,hi⟩
  by_contra h
  have he := (split_scale p (Ne.symm h)).1
  exact hnot (dvd_trans (show p j ∣ groupScale p i by rw [he]; exact dvd_mul_left _ _) hi)

end GraphCounts.Decode
