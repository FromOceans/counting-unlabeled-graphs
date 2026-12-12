import GraphCounts.TapeOrder

/-! Certify successor and boundary predicates by universal constraints and
exact table sizes, with unique auxiliary tables on every nonempty order. -/
namespace GraphCounts.Tableau
open Finset
variable {n : ℕ} {s : Binary (n+1)} (h : StrictOrderTable s)

noncomputable def nextPairs : Binary (n+1) := univ.image fun i : Fin n =>
  (h.numbering.symm i.castSucc,h.numbering.symm i.succ)

theorem nextPairs_card : (nextPairs h).card = n := by
  rw [nextPairs,card_image_of_injective,card_univ,Fintype.card_fin]
  intro i j eq
  exact Fin.ext (congrArg (fun a : Fin (n+1) => a.val) (h.numbering.symm.injective (congrArg Prod.fst eq)))

theorem mem_nextPairs (x y : Fin (n+1)) : (x,y) ∈ nextPairs h ↔ Tape.adjacent s x y := by
  rw [nextPairs,mem_image]
  change _ ↔ (x,y) ∈ s ∧ ¬ ∃ z, (x,z) ∈ s ∧ (z,y) ∈ s
  rw [successor_iff h]
  let p := h.numbering
  change _ ↔ (p y).val = (p x).val + 1
  constructor
  · rintro ⟨i,_,eq⟩
    have l : p.symm i.castSucc = x := congrArg Prod.fst eq
    have r : p.symm i.succ = y := congrArg Prod.snd eq
    rw [← l,← r,p.apply_symm_apply,p.apply_symm_apply]
    rfl
  · intro e
    let i : Fin n := ⟨(p x).val,by have := (p y).isLt; omega⟩
    exact ⟨i,mem_univ _,Prod.ext (p.symm_apply_eq.mpr (Fin.ext rfl))
      (p.symm_apply_eq.mpr (Fin.ext e.symm))⟩

structure Markers (m : ℕ) where
  first : Finset (Fin m)
  last : Finset (Fin m)
  succ : Binary m

def Markers.Valid (b : Markers (n+1)) (s : Binary (n+1)) :=
  b.first.card = 1 ∧ b.last.card = 1 ∧ b.succ.card = n ∧
  (∀ x ∈ b.first, ∀ y, (y,x) ∉ s) ∧ (∀ x ∈ b.last, ∀ y, (x,y) ∉ s) ∧
  (∀ x y, (x,y) ∈ b.succ → (x,y) ∈ s) ∧
  ∀ x y z, (x,y) ∈ b.succ → (x,z) ∈ s → (z,y) ∉ s

noncomputable def markers : Markers (n+1) :=
  ⟨{h.numbering.symm 0},{h.numbering.symm (Fin.last n)},nextPairs h⟩

theorem markers_valid : (markers h).Valid s := by
  refine ⟨card_singleton _,card_singleton _,nextPairs_card h,?_,?_,?_,?_⟩
  · intro x hx
    exact (first_iff h x).mpr ((h.numbering.apply_eq_iff_eq_symm_apply).mpr (mem_singleton.mp hx))
  · intro x hx
    exact (last_iff h x).mpr ((h.numbering.apply_eq_iff_eq_symm_apply).mpr (mem_singleton.mp hx))
  · intro x y e
    exact ((mem_nextPairs h x y).mp e).1
  · intro x y z e xz zy
    exact ((mem_nextPairs h x y).mp e).2 ⟨z,xz,zy⟩

theorem markers_valid_iff (b : Markers (n+1)) : b.Valid s ↔ b = markers h := by
  constructor
  · rintro ⟨hf,hl,hs,first,last,su,between⟩
    have f : b.first = {h.numbering.symm 0} := eq_of_subset_of_card_le
      (fun x hx => mem_singleton.mpr (h.numbering.apply_eq_iff_eq_symm_apply.mp
        ((first_iff h x).mp (first x hx)))) (by simp [hf])
    have l : b.last = {h.numbering.symm (Fin.last n)} := eq_of_subset_of_card_le
      (fun x hx => mem_singleton.mpr (h.numbering.apply_eq_iff_eq_symm_apply.mp
        ((last_iff h x).mp (last x hx)))) (by simp [hl])
    have a : b.succ = nextPairs h := eq_of_subset_of_card_le (by
      rintro ⟨x,y⟩ e
      exact (mem_nextPairs h x y).mpr ⟨su x y e,fun ⟨z,xz,zy⟩ => between x y z e xz zy⟩)
      (by rw [nextPairs_card,hs])
    cases b
    simp_all [markers]
  · rintro rfl
    exact markers_valid h

/-- Once the markers have passed the universal checks, testing an individual
movement uses only table membership and equality. -/
def Markers.move (b : Markers (n+1)) (d : Tape.Direction) (x y : Fin (n+1)) :=
  match d with
  | .stay => x = y
  | .left => (y,x) ∈ b.succ ∨ (x ∈ b.first ∧ x = y)
  | .right => (x,y) ∈ b.succ ∨ (x ∈ b.last ∧ x = y)

theorem marker_move_iff {b : Markers (n+1)} (valid : b.Valid s)
    (d : Tape.Direction) (x y : Fin (n+1)) : b.move d x y ↔ Tape.moveOn h d x = y := by
  rw [(markers_valid_iff h b).mp valid,← Tape.moveRel_iff]
  cases d <;> simp [Markers.move,markers,Tape.moveRel,mem_nextPairs,first_iff h,last_iff h,
    h.numbering.apply_eq_iff_eq_symm_apply]

end GraphCounts.Tableau
