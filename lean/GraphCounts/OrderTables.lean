import GraphCounts.LinkTables
import Mathlib.Order.Interval.Finset.Fin

/-! Decode a strict order relation on the tableau domain by counting predecessors. -/
namespace GraphCounts.Tableau
open Finset
variable {m : ℕ}

structure StrictOrderTable (s : Binary m) : Prop where
  irrefl : ∀ x, (x,x) ∉ s
  trans : ∀ x y z, (x,y) ∈ s → (y,z) ∈ s → (x,z) ∈ s
  total : ∀ x y, x ≠ y → (x,y) ∈ s ∨ (y,x) ∈ s

def predecessors (s : Binary m) (x : Fin m) := univ.filter fun y => (y,x) ∈ s

namespace StrictOrderTable
variable {s : Binary m} (h : StrictOrderTable s)

def rank (x : Fin m) : Fin m := ⟨(predecessors s x).card,by
  suffices e : (predecessors s x).card < (univ : Finset (Fin m)).card by simpa using e
  apply card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨filter_subset _ _,?_⟩)
  intro eq
  have hx : x ∈ predecessors s x := by simpa only [predecessors,eq] using (mem_univ x)
  exact h.irrefl x (mem_filter.mp hx).2⟩

theorem rank_lt {x y : Fin m} (e : (x,y) ∈ s) : h.rank x < h.rank y := by
  change (predecessors s x).card < (predecessors s y).card
  apply card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_,?_⟩)
  · intro z hz
    exact mem_filter.mpr ⟨mem_univ _,h.trans z x y (mem_filter.mp hz).2 e⟩
  · intro eq
    have hx : x ∈ predecessors s x := eq ▸ mem_filter.mpr ⟨mem_univ _,e⟩
    exact h.irrefl x (mem_filter.mp hx).2

theorem rank_iff (x y : Fin m) : h.rank x < h.rank y ↔ (x,y) ∈ s := by
  refine ⟨fun lt => ?_,h.rank_lt⟩
  have ne : x ≠ y := fun eq => (ne_of_lt lt) (congrArg h.rank eq)
  exact (h.total x y ne).resolve_right (fun e => (not_lt_of_gt lt) (h.rank_lt e))

noncomputable def numbering : PermN m := Equiv.ofBijective h.rank
  (Finite.injective_iff_bijective.mp (fun x y eq => by
    by_contra ne
    rcases h.total x y ne with lt | gt
    · exact (ne_of_lt (h.rank_lt lt)) eq
    · exact (ne_of_lt (h.rank_lt gt)) eq.symm))

end StrictOrderTable

def orderOf (p : PermN m) : Binary m := univ.filter fun z => p z.1 < p z.2

theorem orderOf_strict (p : PermN m) : StrictOrderTable (orderOf p) where
  irrefl x := by simp [orderOf]
  trans x y z := by simpa [orderOf] using (@lt_trans _ _ (p x) (p y) (p z))
  total x y h := by simpa [orderOf] using lt_or_gt_of_ne (p.injective.ne h)

theorem orderOf_rank (p : PermN m) (x : Fin m) : (orderOf_strict p).rank x = p x := by
  apply Fin.ext
  change (predecessors (orderOf p) x).card = _
  have eq : (predecessors (orderOf p) x).image p = Iio (p x) := by
    ext y
    obtain ⟨z,rfl⟩ := p.surjective y
    simp [predecessors,orderOf]
  rw [← Fin.card_Iio,← eq,card_image_of_injective _ p.injective]

noncomputable def orderTableEquiv (m : ℕ) :
    {s : Binary m // StrictOrderTable s} ≃ PermN m where
  toFun s := s.property.numbering
  invFun p := ⟨orderOf p,orderOf_strict p⟩
  left_inv s := by
    apply Subtype.ext
    ext ⟨x,y⟩
    simpa [orderOf,StrictOrderTable.numbering] using s.property.rank_iff x y
  right_inv p := Equiv.ext (orderOf_rank p)

theorem orderTables_card (m : ℕ) :
    Nat.card {s : Binary m // StrictOrderTable s} = m.factorial := by
  rw [Nat.card_congr (orderTableEquiv m),Nat.card_eq_fintype_card,Fintype.card_perm,Fintype.card_fin]

/-- The first-order immediate-successor formula picks out consecutive ranks. -/
theorem successor_iff {s : Binary m} (h : StrictOrderTable s) (x y : Fin m) :
    ((x,y) ∈ s ∧ ¬ ∃ z, (x,z) ∈ s ∧ (z,y) ∈ s) ↔
      (h.rank y).val = (h.rank x).val + 1 := by
  simp only [← h.rank_iff]
  constructor
  · rintro ⟨lt,none⟩
    change (h.rank x).val < (h.rank y).val at lt
    by_contra ne
    have gap : (h.rank x).val + 1 < (h.rank y).val := by omega
    let a : Fin m := ⟨_,gap.trans (h.rank y).isLt⟩
    obtain ⟨z,hz⟩ := h.numbering.surjective a
    change h.rank z = a at hz
    exact none ⟨z,by rw [hz]; exact Nat.lt_succ_self _,by rw [hz]; exact gap⟩
  · intro e
    refine ⟨?_,?_⟩
    · change (h.rank x).val < (h.rank y).val
      omega
    rintro ⟨z,l,r⟩
    have l' := Fin.mk_lt_mk.mp l
    have r' := Fin.mk_lt_mk.mp r
    omega

/-- Using a binary order predicate in place of an explicit enumeration
preserves the tableau multiplicity exactly. -/
theorem ordered_tableaux_card {W S : Type} (init : W → S) (next : S → S)
    (ok : S → Prop) (t m k : ℕ) :
    Nat.card (({s : Binary m // StrictOrderTable s} × Links m k) × models init next ok t) =
      (m.factorial * m.factorial ^ k) * Nat.card (accepts init next ok t) := by
  rw [Nat.card_prod,Nat.card_prod,orderTables_card,links_card,
    Nat.card_congr (tableauEquiv init next ok t)]

end GraphCounts.Tableau
