import GraphCounts.CellSum

/-! A numerical predicate for selecting exactly one joint class of tuples.
The predicate only reads histogram indices, never the underlying cycle lists. -/
namespace GraphCounts.Decode
open Finset Mark.Joint
variable {k B r : ℕ} {p : ℕ → ℕ} {n : Fin k → ℕ}

structure Target (k : ℕ) where
  cycles : Fin k → ℕ
  fixed : Fin k → ℕ
  matrix : Fin k → Fin k → ℕ
  symm : ∀ i j, matrix i j = matrix j i

namespace Target
variable (u : Target k)

def digit (a : Cell k) :=
  (if a.val.1 = a.val.2 then 1 else 2) * u.matrix a.val.1 a.val.2

def accepts (p : ℕ → ℕ) (is : List (Fin k)) (c e : ℕ) (m f : ℕ → ℕ) : Prop :=
  coverageScore p k c f = c ∧
  (∀ i : Fin k, readMiss (p i) c (f (p i)) = u.cycles i) ∧
  (∀ i : Fin k, m (groupScale p i) = u.fixed i) ∧
  readMatrix p is c e (f 2) = (orderCells (triangle is)).map u.digit

def realizes (L : Fin k → List ℕ) : Prop :=
  (∀ i, (L i).length = u.cycles i) ∧ (∀ i, (L i).count 1 = u.fixed i) ∧
  ∀ i j, G (L i) (L j) = u.matrix i j

theorem digits_iff (is : List (Fin k)) (ha : ∀ i, i ∈ is) (L : Fin k → List ℕ) :
    (orderCells (triangle is)).map (cellDigit L) = (orderCells (triangle is)).map u.digit ↔
      ∀ i j, G (L i) (L j) = u.matrix i j := by
  rw [List.map_inj_left]
  constructor
  · intro he
    have perm : (orderCells (triangle is)).Perm (triangle is) := List.mergeSort_perm _ _
    have upper (i j : Fin k) (h : i ≤ j) : G (L i) (L j) = u.matrix i j := by
      let a : Cell k := ⟨(i,j),h⟩
      have hm := he a (perm.mem_iff.mpr ((triangle_mem a is).mpr ⟨ha _,ha _⟩))
      exact Nat.mul_left_cancel (by split <;> decide : 0 < if i = j then 1 else 2) hm
    intro i j
    rcases le_total i j with h|h
    · exact upper i j h
    · rw [G_symm,u.symm i j,upper j i h]
  · intro he a _
    simp only [cellDigit,digit,he]

theorem accepts_iff (pr : ∀ i ∈ range k, (p i).Prime)
    (inj : Set.InjOn p ↑(range k)) (is : List (Fin k)) (hn : is.Nodup)
    (ha : ∀ i, i ∈ is) (large : ∀ i : Fin k, (is.map n).sum < p i)
    (hw : TagWindow p k B (2*r^2)) (bound : ∀ i, n i ≤ r)
    (M : List ℕ) (pos : ∀ x ∈ M, 0 < x) (he : M.sum = mergedSize p n is)
    {marks : List ℕ} {m f : ℕ → ℕ} (h2 : 2 ∈ marks)
    (hp : ∀ i : Fin k, p i ∈ marks) (hd : ∀ i : Fin k, groupScale p i ∈ marks)
    (ht : test marks m f (M : Mark.Shape)) :
    u.accepts p is M.length (energy M) m f ↔
      ∃ L : Fin k → List ℕ, GroupTags p L ∧ (∀ i, (L i).sum = n i) ∧
        (combined p L is).Perm M ∧ u.realizes L := by
  have cls (L : Fin k → List ℕ) (w : GroupTags p L) (hs : ∀ i, (L i).sum = n i)
      (perm : (combined p L is).Perm M) :
      ((∀ i : Fin k, readMiss (p i) M.length (f (p i)) = u.cycles i) ∧
       (∀ i : Fin k, m (groupScale p i) = u.fixed i) ∧
       readMatrix p is M.length (energy M) (f 2) = (orderCells (triangle is)).map u.digit)
        ↔ u.realizes L := by
    obtain ⟨hc,hf,hg⟩ := cell_statistics w hw (fun i => (hs i).trans_le (bound i))
      is hn ha perm h2 hp hd ht
    rw [hg,u.digits_iff is ha]
    simp only [realizes,hc,hf]
  rw [accepts,cell_score hp ht,score_image pr inj is hn ha large M pos he]
  constructor
  · rintro ⟨⟨L,w,hs,perm⟩,h⟩
    exact ⟨L,w,hs,perm,(cls L w hs perm).mp h⟩
  · rintro ⟨L,w,hs,perm,h⟩
    exact ⟨⟨L,w,hs,perm⟩,(cls L w hs perm).mpr h⟩

instance decideAccepts (p : ℕ → ℕ) (is : List (Fin k)) (c e : ℕ) (m f : ℕ → ℕ) :
    Decidable (u.accepts p is c e m f) := by unfold accepts; infer_instance

variable {ι : Type} {marks : List ℕ} {c : ℕ}

def select (p : ℕ → ℕ) (is : List (Fin k)) (s : Selection ι marks c) :
    Selection ι marks c where
  cells := s.cells.filter (fun i => u.accepts p is c (s.orbit i) (s.mult i) (s.gcdSum i))
  mult := s.mult
  gcdSum := s.gcdSum
  orbit := s.orbit
  unitSum i hi := s.unitSum i (mem_filter.mp hi).1
  valid i hi := s.valid i (mem_filter.mp hi).1
  unique i hi j hj := s.unique i (mem_filter.mp hi).1 j (mem_filter.mp hj).1

theorem selected_iff (pr : ∀ i ∈ range k, (p i).Prime)
    (inj : Set.InjOn p ↑(range k)) (is : List (Fin k)) (hn : is.Nodup)
    (ha : ∀ i, i ∈ is) (large : ∀ i : Fin k, (is.map n).sum < p i)
    (hw : TagWindow p k B (2*r^2)) (bound : ∀ i, n i ≤ r)
    (h2 : 2 ∈ marks) (hp : ∀ i : Fin k, p i ∈ marks)
    (hd : ∀ i : Fin k, groupScale p i ∈ marks)
    (s : Selection ι marks c) (q : PermN (mergedSize p n is)) :
    q ∈ (u.select p is s).accepted (mergedSize p n is) ↔
      q ∈ s.accepted (mergedSize p n is) ∧
      ∃ L : Fin k → List ℕ, GroupTags p L ∧ (∀ i, (L i).sum = n i) ∧
        (combined p L is).Perm (shape q).parts.toList ∧ u.realizes L := by
  classical
  let M := (shape q).parts.toList
  have hm : (M : Mark.Shape) = (shape q).parts := Multiset.coe_toList _
  have he : E q = energy M := energy_eq_orbits (p := q) hm
  have hc : GraphCounts.cycles q = M.length := by rw [shape_cycles]; simp [M]
  have hs : M.sum = mergedSize p n is := by rw [← Multiset.sum_coe,hm,(shape q).parts_sum]
  have hpos : ∀ x ∈ M, 0 < x := fun x hx => (shape q).parts_pos (Multiset.mem_toList.mp hx)
  have aux (i) (hi : s.matchesCell i q) := u.accepts_iff pr inj is hn ha large hw bound M
    hpos hs h2 hp hd (m := s.mult i) (f := s.gcdSum i) (by rw [hm]; exact hi.2.1)
  simp only [Selection.accepted,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨i,hi,hq⟩
    change s.matchesCell i q at hq
    obtain ⟨hi,ha⟩ := mem_filter.mp hi
    refine ⟨⟨i,hi,hq⟩,(aux i hq).mp ?_⟩
    rw [← hc,← he,hq.1,hq.2.2]
    exact ha
  · rintro ⟨⟨i,hi,hq⟩,h⟩
    refine ⟨i,mem_filter.mpr ⟨hi,?_⟩,hq⟩
    have hh := (aux i hq).mpr h
    rw [← hc,← he,hq.1,hq.2.2] at hh
    exact hh

end Target
end GraphCounts.Decode
