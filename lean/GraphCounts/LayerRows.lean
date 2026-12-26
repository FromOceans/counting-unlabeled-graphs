import GraphCounts.RowLayout

/-! Label every row by its run and its slot. Each constrained row
requests one residue. All other rows can be allocated freely. -/
namespace GraphCounts.BitLayer.Compact
open Finset Taper Triangle
open scoped Classical

structure Strip (d : ℕ) where
  R : Block
  ok : Placed R
  dim : R.d = d

variable {d : ℕ}

def edgeOf (s : Strip d) : ↥(edges d) := ⟨s.R.u, by simpa only [s.dim] using s.ok.lo⟩

theorem strip_ext {s t : Strip d} (e : s.R = t.R) : s = t := by
  cases s; cases t; simp_all only

theorem strip_inj (d : ℕ) : Function.Injective (edgeOf (d := d)) := by
  intro s t h
  exact strip_ext (s.ok.unique t.ok (s.dim.trans t.dim.symm) (congrArg Subtype.val h))

noncomputable instance stripType (d : ℕ) : Fintype (Strip d) :=
  Fintype.ofInjective _ (strip_inj d)

abbrev Piece (d : ℕ) := (s : Strip d) × Fin (s.R.v-s.R.u)

def len (p : Piece d) := p.1.R.w
def target (p : Piece d) := col d p.1.R.t
def rule (p : Piece d) (N : ℕ) := p.2.val < pad d → N % stride d = target p % stride d

noncomputable def fixed (d : ℕ) := univ.filter (fun p : Piece d => p.2.val < pad d)
noncomputable def movable (d : ℕ) := univ.filter (fun p : Piece d => pad d ≤ p.2.val)

theorem fixed_count (d : ℕ) : (fixed d).card ≤ 2*d*pad d := by
  let embed : ↥(fixed d) → Strip d × Fin (pad d) := fun p =>
    ⟨p.val.1,⟨p.val.2.val,(mem_filter.mp p.property).2⟩⟩
  have inj : Function.Injective embed := by
    rintro ⟨⟨s,i⟩,a⟩ ⟨⟨t,j⟩,b⟩ e
    have z : s = t := congrArg Prod.fst e
    subst t
    have g : i = j := Fin.ext (congrArg (fun p => p.2.val) e)
    subst j
    rfl
  have l := Fintype.card_le_of_injective embed inj
  have g := Fintype.card_le_of_injective _ (strip_inj d)
  rw [Fintype.card_coe] at g
  rw [Fintype.card_coe,Fintype.card_prod,Fintype.card_fin] at l
  exact l.trans (Nat.mul_le_mul_right _ (g.trans (edges_le _)))

theorem initial_stock (a : 64 ≤ d) : Stock d len (movable d) 0 := by
  intro w hw
  obtain ⟨b,c⟩ := mem_Icc.mp hw
  obtain ⟨R,r,e,z,_,g⟩ := width_supply a b c
  let s : Strip d := ⟨R,r,e⟩
  let T := (movable d).filter (fun p => len p = w)
  let f : Fin (d/2-pad d) → ↥T := fun i =>
    let j : Fin (R.v-R.u) := ⟨pad d+i.val,by have := i.isLt; omega⟩
    ⟨⟨s,j⟩,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,Nat.le_add_right _ _⟩,z⟩⟩
  have inj : Function.Injective f := by
    intro i j h
    exact Fin.ext (Nat.add_left_cancel (show pad d+i.val = pad d+j.val from
      congrArg (fun p : ↥T => p.val.2.val) h))
  have l := Fintype.card_le_of_injective f inj
  rw [Fintype.card_coe,Fintype.card_fin] at l
  exact l.trans (Nat.le_add_left _ _)

theorem allocate (a : 2^24 ≤ d) (x : ℕ) :
    Layout (len (d := d)) rule x univ := by
  let jobs := (fixed d).toList
  have v : Disjoint jobs.toFinset (movable d) := by
    rw [show jobs.toFinset = fixed d from toList_toFinset _]
    exact disjoint_left.mpr (fun i u w => (not_lt_of_ge (mem_filter.mp w).2) (mem_filter.mp u).2)
  have z : jobs.toFinset ∪ movable d = univ := by
    rw [show jobs.toFinset = fixed d from toList_toFinset _]
    ext p
    simp [fixed,movable,lt_or_ge]
  have p := gap_free a (jobs.map (fun i => (target i,len i))) x
    (by rw [List.length_map]; simpa [jobs] using fixed_count d)
  have c := assemble (rule := rule) (target := target) (fun _ _ h _ => h)
    jobs (nodup_toList _) v (fun i h _ e => False.elim ((not_lt_of_ge (mem_filter.mp h).2) e))
    (initial_stock (by omega)) p
  rwa [z] at c

end GraphCounts.BitLayer.Compact
