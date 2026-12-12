import GraphCounts.TapeCells

/-! Interpret bounded tape movement using the order and equality of positions.
An outward move at either endpoint stays at that endpoint. -/
namespace GraphCounts.Tableau.Tape
variable {n : ℕ} {s : Binary (n+1)} (h : StrictOrderTable s)

def adjacent (s : Binary (n+1)) (x y : Fin (n+1)) :=
  (x,y) ∈ s ∧ ¬ ∃ z, (x,z) ∈ s ∧ (z,y) ∈ s

def moveRel (s : Binary (n+1)) (d : Direction) (x y : Fin (n+1)) : Prop :=
  match d with
  | .stay => x = y
  | .left => adjacent s y x ∨ ((∀ z, (z,x) ∉ s) ∧ x = y)
  | .right => adjacent s x y ∨ ((∀ z, (x,z) ∉ s) ∧ x = y)

def shiftRank (d : Direction) (i : Fin (n+1)) : Fin (n+1) :=
  match d with
  | .stay => i
  | .left => ⟨i.val-1,by have := i.isLt; omega⟩
  | .right => ⟨min (i.val+1) n,by omega⟩

noncomputable def moveOn (d : Direction) (x : Fin (n+1)) :=
  h.numbering.symm (shiftRank d (h.numbering x))

theorem moveRel_iff (d : Direction) (x y : Fin (n+1)) :
    moveRel s d x y ↔ moveOn h d x = y := by
  let p := h.numbering
  have adj (a b) : adjacent s a b ↔ (p b).val = (p a).val + 1 := successor_iff h a b
  have eq : x = y ↔ (p x).val = (p y).val :=
    ⟨fun e => congrArg (fun z => (p z).val) e,fun e => p.injective (Fin.ext e)⟩
  change _ ↔ p.symm _ = y
  rw [Equiv.symm_apply_eq]
  have hx := (p x).isLt
  have hy := (p y).isLt
  cases d with
  | stay => exact p.injective.eq_iff.symm
  | left =>
    simp only [moveRel,adj,first_iff h,eq,Fin.ext_iff,shiftRank,Fin.val_zero]
    change ((p x).val = (p y).val + 1 ∨ (p x).val = 0 ∧ (p x).val = (p y).val) ↔ (p x).val - 1 = (p y).val
    omega
  | right =>
    simp only [moveRel,adj,last_iff h,eq,Fin.ext_iff,shiftRank,Fin.val_last]
    change ((p y).val = (p x).val + 1 ∨ (p x).val = n ∧ (p x).val = (p y).val) ↔ min ((p x).val+1) n = (p y).val
    omega

include h in
theorem unique_destination (d : Direction) (x : Fin (n+1)) : ∃! y, moveRel s d x y :=
  ⟨_,(moveRel_iff h d x _).mpr rfl,fun y e => ((moveRel_iff h d x y).mp e).symm⟩

variable {A Q W : Type} (r : Rule A Q)

def orderCellStep (s : Binary (n+1)) (old new : Fin (n+1) → Cell A Q) :=
  (∀ x, (new x).1 = ((old x).2.elim (old x).1 (fun q => r.write q (old x).1))) ∧
  ∀ x q', (new x).2 = some q' ↔ ∃ y q, (old y).2 = some q ∧
    moveRel s (r.move q (old y).1) y x ∧ r.state q (old y).1 = q'

theorem orderCellStep_iff (old new : Fin (n+1) → Cell A Q) :
    orderCellStep r s old new ↔ localStep (moveOn h) r old new := by
  simp only [orderCellStep,localStep,moveRel_iff h]

variable {t : ℕ} {time : Binary (t+1)} (ht : StrictOrderTable time)
variable (init : W → Config (Fin (n+1)) A Q) (ok : (Fin (n+1) → Cell A Q) → Prop)

/-- All references to time and position in the transition constraints are
relational. Initial and final row conditions are supplied by the verifier. -/
def gridLegal (time : Binary (t+1)) (space : Binary (n+1)) (w : W)
    (rows : Fin (t+1) → Fin (n+1) → Cell A Q) :=
  (∀ x, (∀ y, (y,x) ∉ time) → rows x = encode (init w)) ∧
  (∀ x y, adjacent time x y → orderCellStep r space (rows x) (rows y)) ∧
  ∀ x, (∀ y, (x,y) ∉ time) → ok (rows x)

theorem gridLegal_iff (w : W) (rows : Fin (t+1) → Fin (n+1) → Cell A Q) :
    gridLegal r init ok time s w rows ↔
      legalCells (moveOn h) r init ok t w (rows ∘ ht.numbering.symm) := by
  let p := ht.numbering
  have adj (x y) : adjacent time x y ↔ (p y).val = (p x).val+1 := successor_iff ht x y
  constructor
  · rintro ⟨start,tr,finish⟩
    refine ⟨start _ ((first_iff ht _).mpr (p.apply_symm_apply _)),?_,
      finish _ ((last_iff ht _).mpr (p.apply_symm_apply _))⟩
    intro i
    apply (orderCellStep_iff h r _ _).mp
    exact tr _ _ ((adj (p.symm i.castSucc) (p.symm i.succ)).mpr (by simp))
  · rintro ⟨start,tr,finish⟩
    refine ⟨fun x hx => ?_,fun x y xy => ?_,fun x hx => ?_⟩
    · have e : p x = 0 := (first_iff ht x).mp hx
      simpa [Function.comp_def,← e,p] using start
    · have e := (adj x y).mp xy
      let i : Fin t := ⟨(p x).val,by have := (p y).isLt; omega⟩
      have ex : i.castSucc = p x := Fin.ext rfl
      have ey : i.succ = p y := Fin.ext e.symm
      apply (orderCellStep_iff h r _ _).mpr
      simpa only [Function.comp_apply,ex,ey,p,Equiv.symm_apply_apply] using tr i
    · have e : p x = Fin.last t := (last_iff ht x).mp hx
      simpa [Function.comp_def,← e,p] using finish

noncomputable def gridRunEquiv :
    {z : W × (Fin (t+1) → Fin (n+1) → Cell A Q) // gridLegal r init ok time s z.1 z.2} ≃
      accepts init (step (moveOn h) r) (ok ∘ encode) t := by
  let e := (Equiv.refl W).prodCongr (Equiv.arrowCongr ht.numbering
    (Equiv.refl (Fin (n+1) → Cell A Q)))
  apply Equiv.trans _ (cellRunEquiv (moveOn h) r init ok t)
  exact e.subtypeEquiv fun z => gridLegal_iff h r ht init ok z.1 z.2

end GraphCounts.Tableau.Tape
