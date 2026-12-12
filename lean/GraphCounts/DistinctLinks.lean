import GraphCounts.GridLayout
import GraphCounts.LinkTables

/-! The grid uses a singleton schema for a link from a role to itself.
Only triangles on three distinct roles need a three-coordinate test. -/
namespace GraphCounts.Tableau
variable {m : ℕ}

def DistinctTriangles (s : Fin 6 → Fin 6 → Binary m) :=
  ∀ i j l, i ≠ j → j ≠ l → i ≠ l →
    ∀ x y z, (x,y) ∈ s i j → (y,z) ∈ s j l → (x,z) ∈ s i l

theorem third_role (i j : Fin 6) : ∃ l : Fin 6, j ≠ l ∧ i ≠ l := by
  revert i j
  decide

theorem coherent_of_distinct (p : Fin 6 → Fin 6 → PermN m)
    (diag : ∀ i, p i i = 1)
    (tri : DistinctTriangles (fun i j => graphOf (p i j))) :
    ∀ i j l, p j l * p i j = p i l := by
  have comp (i j l : Fin 6) (ij : i ≠ j) (jl : j ≠ l) (il : i ≠ l) :
      p j l * p i j = p i l := by
    apply Equiv.ext
    intro x
    exact ((graph_mem _ _ _).mp (tri i j l ij jl il x _ _
      ((graph_mem _ _ _).mpr rfl) ((graph_mem _ _ _).mpr rfl))).symm
  intro i j l
  by_cases ij : i = j
  · subst j
    rw [diag,mul_one]
  by_cases jl : j = l
  · subst l
    rw [diag,one_mul]
  by_cases il : i = l
  · subst l
    obtain ⟨k,jk,ik⟩ := third_role i j
    apply mul_left_cancel (a := p i k)
    rw [← mul_assoc,comp j i k (Ne.symm ij) ik jk,comp i j k ij jk ik,diag,mul_one]
  exact comp i j l ij jl il

def LocalLinks (m : ℕ) :=
  {s : Fin 6 → Fin 6 → Binary m // (∀ i, s i i = graphOf 1) ∧
    (∀ i j, i ≠ j → Matching (s i j)) ∧ DistinctTriangles s}

noncomputable def localLinksEquiv (m : ℕ) : LocalLinks m ≃ LinkTables m 5 := by
  apply Equiv.subtypeEquivRight
  intro s
  constructor
  · rintro ⟨diag,off,tri⟩
    have all (i j) : Matching (s i j) := by
      by_cases e : i = j
      · subst j
        rw [diag]
        exact graph_matching _
      exact off i j e
    refine ⟨all,?_⟩
    choose p hp using fun i j => ((matching_iff _).mp (all i j)).exists
    have pd (i) : p i i = 1 :=
      ((matching_iff _).mp (all i i)).unique (hp i i) (diag i)
    have e : s = fun i j => graphOf (p i j) := funext fun i => funext (hp i)
    rw [e] at tri ⊢
    exact (graphs_coherent p).mpr (coherent_of_distinct p pd tri)
  · rintro ⟨all,tri⟩
    refine ⟨?_,fun i j _ => all i j,fun i j l _ _ _ => tri i j l⟩
    intro i
    obtain ⟨p,hp,_⟩ := (matching_iff _).mp (all i i)
    have e : p = 1 := by
      apply Equiv.ext
      intro x
      have h (y) : (y,p y) ∈ s i i := hp ▸ (graph_mem _ _ _).mpr rfl
      have hx := tri i i i x _ _ (h x) (h (p x))
      rw [hp,graph_mem] at hx
      exact p.injective hx.symm
    rw [hp,e]

theorem localLinks_card (m : ℕ) : Nat.card (LocalLinks m) = m.factorial ^ 5 := by
  rw [Nat.card_congr (localLinksEquiv m),linkTables_card]

namespace Tape.GridClause.Layout
open Finset

abbrev LinkRows (m : ℕ) := (i j : Fin 6) → (↥({i.val,j.val} : Finset ℕ) → Fin m) → Bool

def readLinks (f : LinkRows m) (i j : Fin 6) : Binary m :=
  univ.filter fun z => (i = j → z.1 = z.2) ∧
    f i j (fun a => if a.val = i.val then z.1 else z.2) = true

def writeLinks (s : Fin 6 → Fin 6 → Binary m) : LinkRows m :=
  fun i j x => decide ((x ⟨i.val,by simp⟩,x ⟨j.val,by simp⟩) ∈ s i j)

theorem write_read (f : LinkRows m) : writeLinks (readLinks f) = f := by
  funext i j x
  have eq : (fun a : ↥({i.val,j.val} : Finset ℕ) =>
      if a.val = i.val then x ⟨i.val,by simp⟩ else x ⟨j.val,by simp⟩) = x := by
    funext a
    split
    · next h => exact congrArg x (Subtype.ext h.symm)
    · next h =>
      have e := (mem_insert.mp a.property).resolve_left h
      exact congrArg x (Subtype.ext (mem_singleton.mp e).symm)
  have diag : i = j → x ⟨i.val,by simp⟩ = x ⟨j.val,by simp⟩ := by
    intro e
    exact congrArg x (Subtype.ext (congrArg Fin.val e))
  simp only [writeLinks,readLinks,mem_filter,mem_univ,true_and,eq]
  simp
  exact fun _ => or_iff_not_imp_left.mpr fun h => diag (not_not.mp h)

theorem read_write (s : LocalLinks m) : readLinks (writeLinks s.val) = s.val := by
  funext i j
  ext ⟨x,y⟩
  by_cases e : i = j
  · subst j
    simp [readLinks,writeLinks,s.property.1,graph_mem]
  · have ne : j.val ≠ i.val := fun h => e (Fin.ext h.symm)
    simp [readLinks,writeLinks,e,ne]

noncomputable def linkRowsEquiv (m : ℕ) :
    {f : LinkRows m // ∃ s : LocalLinks m, readLinks f = s.val} ≃ LocalLinks m where
  toFun f := ⟨readLinks f.val,by obtain ⟨s,e⟩ := f.property; rw [e]; exact s.property⟩
  invFun s := ⟨writeLinks s.val,s,read_write s⟩
  left_inv f := Subtype.ext (write_read f.val)
  right_inv s := Subtype.ext (read_write s)

theorem linkRows_card (m : ℕ) :
    Nat.card {f : LinkRows m // ∃ s : LocalLinks m, readLinks f = s.val} = m.factorial ^ 5 := by
  rw [Nat.card_congr (linkRowsEquiv m),localLinks_card]

end Tape.GridClause.Layout
end GraphCounts.Tableau
