import GraphCounts.RoundStock

/-! Glue allocated intervals without moving previously assigned rows. -/
namespace GraphCounts.BitLayer.Compact
open Finset

variable {α : Type}

def Layout (width : α → ℕ) (rule : α → ℕ → Prop) (x : ℕ) (s : Finset α) :=
  ∃ F : α → ℕ, (∀ i ∈ s, x ≤ F i ∧ F i + width i ≤ x + ∑ j ∈ s, width j) ∧
    (∀ i ∈ s, rule i (F i)) ∧
    ∀ i ∈ s, ∀ j ∈ s, i ≠ j → F i + width i ≤ F j ∨ F j + width j ≤ F i

variable {width : α → ℕ} {rule : α → ℕ → Prop} {s t : Finset α} {x : ℕ}

theorem single_layout {i : α} (a : rule i x) : Layout width rule x {i} := by
  refine ⟨fun _ => x,?_,?_,?_⟩ <;> simp [a]

variable [DecidableEq α]

theorem glue (a : Layout width rule x s)
    (b : Layout width rule (x+∑ j ∈ s, width j) t) (u : Disjoint s t) :
    Layout width rule x (s∪t) := by
  obtain ⟨f,e,r,m⟩ := a
  obtain ⟨g,p,q,n⟩ := b
  have l (i : α) (h : i ∈ t) : i ∉ s := disjoint_left.mp u.symm h
  refine ⟨fun i => if i ∈ s then f i else g i,?_,?_,?_⟩
  · intro i hi
    dsimp only
    rw [sum_union u]
    rcases mem_union.mp hi with h|h
    · rw [if_pos h]; have := e i h; omega
    · rw [if_neg (l i h)]; have := p i h; omega
  · intro i hi
    dsimp only
    rcases mem_union.mp hi with h|h
    · rw [if_pos h]; exact r i h
    · rw [if_neg (l i h)]; exact q i h
  · intro i hi j hj v
    dsimp only
    rcases mem_union.mp hi with h|h <;> rcases mem_union.mp hj with k|k
    · rw [if_pos h,if_pos k]; exact m i h j k v
    · rw [if_pos h,if_neg (l j k)]; exact Or.inl ((e i h).2.trans (p j k).1)
    · rw [if_neg (l i h),if_pos k]; exact Or.inr ((e j k).2.trans (p i h).1)
    · rw [if_neg (l i h),if_neg (l j k)]; exact n i h j k v

theorem free_layout (x : ℕ) (b : ∀ i ∈ s, ∀ z, rule i z) : Layout width rule x s := by
  induction s using Finset.induction_on generalizing x with
  | empty => exact ⟨fun _ => 0,by simp⟩
  | @insert i s h ih =>
    rw [← singleton_union]
    exact glue (single_layout (b i (mem_insert_self _ _) _))
      (ih _ (fun j hj => b j (mem_insert_of_mem hj))) (by simpa using h)

theorem assemble {d : ℕ} {f : ℕ → ℕ} {target : α → ℕ}
    (legal : ∀ i z, z % Triangle.stride d = target i % Triangle.stride d → rule i z)
    (jobs : List α) (u : jobs.Nodup) (v : Disjoint jobs.toFinset s)
    (free : ∀ i ∈ s, ∀ z, rule i z)
    (b : Stock d width s f)
    (p : Packs d x (jobs.map (fun i => (target i,width i))) f) :
    Layout width rule x (jobs.toFinset ∪ s) := by
  induction jobs generalizing x s f with
  | nil => simpa using (free_layout (width := width) x free)
  | cons i jobs ih =>
    rw [List.nodup_cons] at u
    rw [List.toFinset_cons,disjoint_insert_left] at v
    rw [List.map_cons] at p
    cases p with
    | step g e q =>
      obtain ⟨t,h,l,r⟩ := withdraw b q.bound
      have sub : s \ t ⊆ s := sdiff_subset
      have m := ih u.2 (Disjoint.mono_right sub v.2) (fun j hj => free j (sub hj)) r q
      have y : Disjoint ({i} : Finset α) (jobs.toFinset ∪ (s \ t)) := by
        simp [u.1,v.1]
      have z := single_layout (width := width) (legal i _ e)
      have w : Layout width rule (x+span d g+∑ j ∈ ({i} : Finset α), width j)
          (jobs.toFinset ∪ (s \ t)) := by simpa using m
      have k := glue z w y
      rw [← l] at k
      have dis : Disjoint t ({i} ∪ (jobs.toFinset ∪ (s \ t))) := by
        apply disjoint_left.mpr
        intro j hj hj'
        rcases mem_union.mp hj' with a|a
        · have ij := mem_singleton.mp a
          exact v.1 (ij ▸ h hj)
        rcases mem_union.mp a with c|c
        · exact disjoint_left.mp v.2 c (h hj)
        · exact (mem_sdiff.mp c).2 hj
      have full := glue (free_layout x (fun j hj => free j (h hj))) k dis
      have eq : t ∪ ({i} ∪ (jobs.toFinset ∪ (s \ t))) = (i::jobs).toFinset ∪ s := by
        ext j
        have e : j ∈ t → j ∈ s := fun a => h a
        simp only [mem_union,mem_sdiff,mem_singleton,List.mem_toFinset,List.mem_cons]
        tauto
      rwa [eq] at full

end GraphCounts.BitLayer.Compact
