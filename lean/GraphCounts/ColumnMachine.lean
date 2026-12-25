import GraphCounts.TargetMachine

/-! An entire column of the selected histogram. The constraint at mark 1
fixes the cycle count, hence at most one summand in that column survives. -/
namespace GraphCounts.While.Params
open Decode Mark.Joint Finset
variable {k : ℕ}

noncomputable def entry (n : Fin k → ℕ) (u : Target k) (c i : ℕ) (m f : ℕ → ℕ) :=
  if u.accepts (tagsFor n) (indices k) c i m f then cell (planSize n) c (marks n) m f i else 0

noncomputable def column (n : Fin k → ℕ) (u : Target k) (i : ℕ) (m f : ℕ → ℕ) :=
  if f 1 ≤ planSize n then entry n u (f 1) i m f else 0

theorem marks_pos (n : Fin k → ℕ) : ∀ d ∈ marks n, 0 < d :=
  planMarks_pos (B := planBase n) (by unfold planBase; omega)

theorem column_eq (n : Fin k → ℕ) (u : Target k) (i : ℕ) (m f : ℕ → ℕ) :
    (∑ c : Fin (planSize n+1), entry n u c.val i m f) = column n u i m f := by
  have off (j : ℕ) (hj : f 1 ≠ j) : entry n u j i m f = 0 := by
    unfold entry
    split
    · by_contra he
      exact hj (cell_feasible (by simp [marks,planMarks]) (marks_pos n) he).1
    · rfl
  unfold column
  split
  · next h =>
      let j : Fin (planSize n+1) := ⟨f 1,Nat.lt_succ_of_le h⟩
      rw [sum_eq_single_of_mem j (mem_univ _)]
      intro l _ ne
      exact off _ (fun e => ne (Fin.ext e.symm))
  · next h =>
      apply sum_eq_zero
      intro l _
      exact off _ (by omega)

variable {X : Type} {C : Params X} {n : X → Fin k → ℕ} {u : X → Target k}
variable {i c : X → ℕ} {m f : X → ℕ → ℕ}

def Lookup (C : Params X) (m : X → ℕ → ℕ) :=
  ∀ {d : X → ℕ}, C.Small d → C.Small (fun z => m z (d z))

theorem entry_with {o : X → ℕ → ℕ} (g : C.Reads o)
    (ag : ∀ z, ∀ j ∈ tupleQueries (n z), o z j = GraphCounts.a j) (a : ∀ j, C.Small (fun z => n z j))
    (b : C.TargetData u) (h : C.Small c) (e : C.Small i) (r : C.Lookup m) (s : C.Lookup f)
    (hc : ∀ z, c z ≤ planSize (n z)) :
    C.Large (fun z => entry (n z) (u z) (c z) (i z) (m z) (f z)) := by
  have w := tags_small (n := n) a
  have chk := target_check (p := fun z => tagsFor (n z)) (m := m) (f := f) w b h e
    (s (Small.const C 2)) (fun j => s (w j))
    (fun j => r (group_small (p := fun z => tagsFor (n z)) w j))
  have len := candidates_small (n := n) a
  have cells : C.Cells (candidates n) m f := by
    refine ⟨?_,len,fun j hj => r (len j hj),fun j hj => s (len j hj)⟩
    intro j hj z
    apply marks_pos (n z)
    rw [marks,← candidates_eq]
    exact List.mem_dedup.mpr (List.mem_map.mpr ⟨j,hj,rfl⟩)
  have t := cell_with g (by
    intro z j hj
    rw [candidates_eq] at hj
    exact ag z j hj) (merged_small (n := n) a) h e cells (s (Small.const C 2))
    (s (Small.const C 1)) hc (fun _ => by simp [row,candidates])
    (fun _ => by simp [row,candidates])
  have eq (z : X) : cell (planSize (n z)) (c z) (marks (n z)) (m z) (f z) (i z) =
      cell (planSize (n z)) (c z) (row (candidates n) z) (m z) (f z) (i z) := by
    rw [marks,← candidates_eq,cell_dedup]
  simp only [entry,eq]
  exact chk.choose t (Large.const C 0)

theorem entry_large (g : GraphTapePoly) (a : ∀ j, C.Small (fun z => n z j))
    (b : C.TargetData u) (h : C.Small c) (e : C.Small i) (r : C.Lookup m) (s : C.Lookup f)
    (hc : ∀ z, c z ≤ planSize (n z)) :
    C.Large (fun z => entry (n z) (u z) (c z) (i z) (m z) (f z)) :=
  entry_with (n := n) (graph_reads C g) (fun _ _ _ => rfl) a b h e r s hc

theorem column_with {o : X → ℕ → ℕ} (g : C.Reads o)
    (ag : ∀ z, ∀ j ∈ tupleQueries (n z), o z j = GraphCounts.a j) (a : ∀ j, C.Small (fun z => n z j))
    (b : C.TargetData u) (e : C.Small i) (r : C.Lookup m) (s : C.Lookup f) :
    C.Large (fun z => column (n z) (u z) (i z) (m z) (f z)) := by
  have q := s (Small.const C 1)
  have N := merged_small (n := n) a
  have t := entry_with (n := n) g ag a b (N.sub (N.sub q)) e r s (fun _ => Nat.sub_le _ _)
  convert (q.le N).choose t (Large.const C 0) using 1
  funext z
  dsimp only [column]
  split
  · next h => rw [Nat.sub_sub_self h]
  · rfl

theorem column_large (g : GraphTapePoly) (a : ∀ j, C.Small (fun z => n z j))
    (b : C.TargetData u) (e : C.Small i) (r : C.Lookup m) (s : C.Lookup f) :
    C.Large (fun z => column (n z) (u z) (i z) (m z) (f z)) :=
  column_with (n := n) (graph_reads C g) (fun _ _ _ => rfl) a b e r s

end GraphCounts.While.Params
