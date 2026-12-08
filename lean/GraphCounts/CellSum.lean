import GraphCounts.CellStatistics

/-! Pool any duplicate-free selection of marked histogram cells using one
finite answer vector. Cell identifiers need only distinguish marked coordinates. -/
namespace GraphCounts.Mark.Joint
open Finset Decode
variable {ι : Type} {n c t : ℕ} {L : List ℕ}

structure Selection (ι : Type) (L : List ℕ) (c : ℕ) where
  cells : Finset ι
  mult : ι → ℕ → ℕ
  gcdSum : ι → ℕ → ℕ
  orbit : ι → ℕ
  unitSum : ∀ i ∈ cells, gcdSum i 1 = c
  valid : ∀ i ∈ cells, ∀ d ∈ L, 0 < d ∧ mult i d ≤ c ∧ gcdSum i d ≤ d*c
  unique : ∀ i ∈ cells, ∀ j ∈ cells, orbit i = orbit j →
    (∀ d ∈ L, mult i d = mult j d ∧ gcdSum i d = gcdSum j d) → i = j

namespace Selection
variable (s : Selection ι L c)

noncomputable def matchesCell (i : ι) (p : PermN n) : Prop :=
  cycles p = c ∧ test L (s.mult i) (s.gcdSum i) (shape p).parts ∧ E p = s.orbit i

theorem unique_match {i j : ι} (hi : i ∈ s.cells) (hj : j ∈ s.cells)
    {p : PermN n} (a : s.matchesCell i p) (b : s.matchesCell j p) : i = j := by
  apply s.unique i hi j hj (a.2.2.symm.trans b.2.2)
  have ha := a.2.1
  have hb := b.2.1
  simp only [test,List.all_eq_true,decide_eq_true_eq] at ha hb
  intro d hd
  exact ⟨(ha d hd).1.symm.trans (hb d hd).1,(ha d hd).2.symm.trans (hb d hd).2⟩

def read (n t : ℕ) (v : ↥(queries (dilate t L) (t*n) c) → ℕ) :=
  ∑ i ∈ s.cells, unweighted n c t L (s.mult i) (s.gcdSum i) v (s.orbit i)

open scoped Classical in
noncomputable def accepted (n : ℕ) :=
  (univ : Finset (PermN n)).filter (fun p => ∃ i ∈ s.cells, s.matchesCell i p)

theorem read_correct (ht : t%2 = 1) (hb : n.factorial < 2^t)
    (hc : c ≤ n) (hn : L.Nodup) (h1 : 1 ∈ L) (h2 : 2 ∈ L)
    (v : ↥(queries (dilate t L) (t*n) c) → ℕ) (hv : ∀ j, v j = a j.val) :
    s.read n t v = (s.accepted n).card := by
  classical
  have he (i) (hi : i ∈ s.cells) :
      unweighted n c t L (s.mult i) (s.gcdSum i) v (s.orbit i) =
        ∑ p : PermN n, if s.matchesCell i p then 1 else 0 := by
    rw [unweighted_correct _ _ ht hb hc hn h1 h2 (s.unitSum i hi) (s.valid i hi) v hv,
      sum_boole,Nat.cast_id]
    congr 1
    ext p
    simp only [mem_filter,matchesCell]
  unfold read
  rw [sum_congr rfl he,sum_comm,accepted,← Nat.cast_id
    ((univ : Finset (PermN n)).filter (fun p => ∃ i ∈ s.cells, s.matchesCell i p)).card,
    ← sum_boole]
  apply sum_congr rfl
  intro p _
  split
  · rename_i h
    obtain ⟨i,hi,hm⟩ := h
    rw [sum_eq_single_of_mem i hi,if_pos hm]
    intro j hj hn
    exact if_neg (fun hh => hn (s.unique_match hj hi hh hm))
  · rename_i h
    exact sum_eq_zero fun i hi => if_neg (fun hm => h ⟨i,hi,hm⟩)

end Selection

def allQueries (L : List ℕ) (n t : ℕ) :=
  univ.biUnion fun j : Fin (n+1) => queries (dilate t L) (t*n) j.val

theorem query_mem (j : Fin (n+1)) (i : ↥(queries (dilate t L) (t*n) j.val)) :
    i.val ∈ allQueries L n t :=
  mem_biUnion.mpr ⟨j,mem_univ _,i.property⟩

def readAll (n t : ℕ) (s : ∀ j : Fin (n+1), Selection ι L j.val)
    (v : ↥(allQueries L n t) → ℕ) :=
  ∑ j : Fin (n+1), (s j).read n t (fun i => v ⟨i.val,query_mem j i⟩)

theorem readAll_correct (ht : t%2 = 1) (hb : n.factorial < 2^t)
    (hn : L.Nodup) (h1 : 1 ∈ L) (h2 : 2 ∈ L)
    (s : ∀ j : Fin (n+1), Selection ι L j.val)
    (v : ↥(allQueries L n t) → ℕ) (hv : ∀ i, v i = a i.val) :
    readAll n t s v = (univ.biUnion fun j : Fin (n+1) => (s j).accepted n).card := by
  classical
  have hc (j : Fin (n+1)) (p : PermN n) (hp : p ∈ (s j).accepted n) : cycles p = j.val := by
    obtain ⟨i,_,hm⟩ := (mem_filter.mp hp).2
    exact hm.1
  have hd : (↑(univ : Finset (Fin (n+1))) : Set (Fin (n+1))).PairwiseDisjoint
      (fun j => (s j).accepted n) := by
    intro i _ j _ h
    exact disjoint_left.mpr fun {p} hi hj => h (Fin.ext ((hc i p hi).symm.trans (hc j p hj)))
  rw [card_biUnion hd,readAll]
  apply sum_congr rfl
  intro j _
  exact (s j).read_correct ht hb (Nat.le_of_lt_succ j.isLt) hn h1 h2 _
    (fun i => hv ⟨i.val,query_mem j i⟩)

end GraphCounts.Mark.Joint
