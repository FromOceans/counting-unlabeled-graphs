import GraphCounts.OrderTables

/-! Enforce deterministic tableau rows at the endpoints and adjacent pairs of a
strict order on the actual time domain. -/
namespace GraphCounts.Tableau
noncomputable section
variable {t : ℕ} {s : Binary (t+1)} (h : StrictOrderTable s)

theorem first_iff (x : Fin (t+1)) : (∀ y, (y,x) ∉ s) ↔ h.numbering x = 0 := by
  change (∀ y, (y,x) ∉ s) ↔ h.rank x = 0
  simp only [← h.rank_iff]
  constructor
  · intro e
    obtain ⟨y,hy⟩ := h.numbering.surjective 0
    change h.rank y = 0 at hy
    exact le_antisymm (le_of_not_gt (hy ▸ e y)) (Fin.zero_le _)
  · intro e y
    rw [e]
    exact not_lt_of_ge (Fin.zero_le _)

theorem last_iff (x : Fin (t+1)) : (∀ y, (x,y) ∉ s) ↔ h.numbering x = Fin.last t := by
  change (∀ y, (x,y) ∉ s) ↔ h.rank x = Fin.last t
  simp only [← h.rank_iff]
  constructor
  · intro e
    obtain ⟨y,hy⟩ := h.numbering.surjective (Fin.last t)
    change h.rank y = Fin.last t at hy
    exact le_antisymm (Fin.le_last _) (le_of_not_gt (hy ▸ e y))
  · intro e y
    rw [e]
    exact not_lt_of_ge (Fin.le_last _)

variable {W S : Type} (init : W → S) (next : S → S) (ok : S → Prop)

def orderedLegal (s : Binary (t+1)) (w : W) (row : Fin (t+1) → S) :=
  (∀ x, (∀ y, (y,x) ∉ s) → row x = init w) ∧
  (∀ x y, (x,y) ∈ s → (¬ ∃ z, (x,z) ∈ s ∧ (z,y) ∈ s) → row y = next (row x)) ∧
  ∀ x, (∀ y, (x,y) ∉ s) → ok (row x)

theorem orderedLegal_iff (w : W) (row : Fin (t+1) → S) :
    orderedLegal init next ok s w row ↔ legal init next ok t w (row ∘ h.numbering.symm) := by
  let p := h.numbering
  have adj (x y) : ((x,y) ∈ s ∧ ¬ ∃ z, (x,z) ∈ s ∧ (z,y) ∈ s) ↔
      (p y).val = (p x).val + 1 := successor_iff h x y
  constructor
  · rintro ⟨start,step,finish⟩
    refine ⟨start _ ((first_iff h _).mpr (p.apply_symm_apply _)),?_,
      finish _ ((last_iff h _).mpr (p.apply_symm_apply _))⟩
    intro i
    have e := (adj (p.symm i.castSucc) (p.symm i.succ)).mpr (by simp)
    exact step _ _ e.1 e.2
  · rintro ⟨start,step,finish⟩
    refine ⟨fun x hx => ?_,fun x y xy gap => ?_,fun x hx => ?_⟩
    · have e : p x = 0 := (first_iff h x).mp hx
      simpa [Function.comp_def,← e,p] using start
    · have e := (adj x y).mp ⟨xy,gap⟩
      let i : Fin t := ⟨(p x).val,by have := (p y).isLt; omega⟩
      have ex : i.castSucc = p x := Fin.ext rfl
      have ey : i.succ = p y := Fin.ext e.symm
      simpa only [Function.comp_apply,ex,ey,p,Equiv.symm_apply_apply] using step i
    · have e : p x = Fin.last t := (last_iff h x).mp hx
      simpa [Function.comp_def,← e,p] using finish

/-- For a fixed order the constraints admit one tableau for each accepting
witness, including when the domain consists of a single time point. -/
def orderedRunEquiv :
    {z : W × (Fin (t+1) → S) // orderedLegal init next ok s z.1 z.2} ≃
      accepts init next ok t := by
  let reindex : (Fin (t+1) → S) ≃ (Fin (t+1) → S) :=
    Equiv.arrowCongr h.numbering (Equiv.refl S)
  let e := (Equiv.refl W).prodCongr reindex
  apply Equiv.trans _ (tableauEquiv init next ok t)
  exact e.subtypeEquiv fun z => orderedLegal_iff h init next ok z.1 z.2

/-- The time-order relation and the time-indexed tableau are counted jointly. -/
theorem orderedRuns_card :
    Nat.card ((q : {s : Binary (t+1) // StrictOrderTable s}) ×
      {z : W × (Fin (t+1) → S) // orderedLegal init next ok q.val z.1 z.2}) =
      (t+1).factorial * Nat.card (accepts init next ok t) := by
  let e := Equiv.sigmaCongrRight fun q : {s : Binary (t+1) // StrictOrderTable s} =>
    orderedRunEquiv q.property init next ok
  rw [Nat.card_congr (e.trans (Equiv.sigmaEquivProd _ _)),Nat.card_prod,orderTables_card]

end
end GraphCounts.Tableau
