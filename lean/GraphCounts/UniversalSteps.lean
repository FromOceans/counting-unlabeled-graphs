import GraphCounts.OrderMarkers

/-! Universal head-update checks. The old head forces the state at every
destination, including the absence of a state at all other positions. -/
namespace GraphCounts.Tableau.Tape
variable {A Q W : Type} {n t : ℕ} {s : Binary (n+1)} (h : StrictOrderTable s)
variable (r : Rule A Q) (b : Markers (n+1))

def universalStep (old new : Fin (n+1) → Cell A Q) :=
  (∀ x, (new x).1 = (old x).2.elim (old x).1 (fun q => r.write q (old x).1)) ∧
  ∀ y q, (old y).2 = some q → ∀ x,
    (b.move (r.move q (old y).1) y x → (new x).2 = some (r.state q (old y).1)) ∧
    (¬ b.move (r.move q (old y).1) y x → (new x).2 = none)

theorem universalStep_iff (vb : b.Valid s) (c : Config (Fin (n+1)) A Q)
    (new : Fin (n+1) → Cell A Q) :
    universalStep r b (encode c) new ↔ new = encode (step (moveOn h) r c) := by
  simp only [universalStep,marker_move_iff h vb]
  constructor
  · rintro ⟨symb,head⟩
    funext x
    apply Prod.ext
    · have e := symb x
      by_cases atHead : x = c.head <;> simpa [encode,step,atHead] using e
    · have e := head c.head c.state (by simp [encode]) x
      by_cases dest : (step (moveOn h) r c).head = x
      · simpa [encode,dest.symm] using e.1 dest
      · simpa [encode,Ne.symm dest] using e.2 dest
  · rintro rfl
    constructor
    · intro x
      by_cases atHead : x = c.head <;> simp [encode,step,atHead]
    · intro y q eq x
      by_cases atHead : y = c.head
      · subst y
        have st : c.state = q := by simpa [encode] using eq
        subst q
        change (_ = x → _) ∧ (_ ≠ x → _)
        exact ⟨fun e => by simp [encode,step]; exact e.symm,fun e => by simp [encode,step]; exact Ne.symm e⟩
      · simp [encode,atHead] at eq

variable {time : Binary (t+1)} (ht : StrictOrderTable time) (bt : Markers (t+1))
variable (init : W → Config (Fin (n+1)) A Q) (ok : (Fin (n+1) → Cell A Q) → Prop)

def universalGrid (w : W) (rows : Fin (t+1) → Fin (n+1) → Cell A Q) :=
  (∀ x ∈ bt.first, rows x = encode (init w)) ∧
  (∀ x y, (x,y) ∈ bt.succ → universalStep r b (rows x) (rows y)) ∧
  ∀ x ∈ bt.last, ok (rows x)

theorem universalGrid_iff (vb : b.Valid s) (vt : bt.Valid time) (w : W)
    (rows : Fin (t+1) → Fin (n+1) → Cell A Q) :
    universalGrid r b bt init ok w rows ↔
      (∀ x, rows x = encode (run (step (moveOn h) r) (init w) (ht.numbering x).val)) ∧
      ok (encode (run (step (moveOn h) r) (init w) t)) := by
  rw [(markers_valid_iff ht bt).mp vt]
  let p := ht.numbering
  let cfg := run (step (moveOn h) r) (init w)
  constructor
  · rintro ⟨start,tr,finish⟩
    have force (i : Fin (t+1)) : rows (p.symm i) = encode (cfg i.val) := by
      induction i using Fin.induction with
      | zero => exact start _ (Finset.mem_singleton_self _)
      | succ i ih =>
        have e := tr (p.symm i.castSucc) (p.symm i.succ)
          (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
        rw [ih] at e
        exact (universalStep_iff h r b vb _ _).mp e
    refine ⟨fun x => by simpa [p] using force (p x),?_⟩
    have e := finish (p.symm (Fin.last t)) (Finset.mem_singleton_self _)
    rw [force] at e
    exact e
  · rintro ⟨force,finish⟩
    refine ⟨?_,?_,?_⟩
    · intro x hx
      obtain rfl := Finset.mem_singleton.mp hx
      simpa using force (ht.numbering.symm 0)
    · intro x y e
      obtain ⟨i,_,eq⟩ := Finset.mem_image.mp e
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      rw [force,force]
      simp only [Equiv.apply_symm_apply]
      exact (universalStep_iff h r b vb _ _).mpr rfl
    · intro x hx
      obtain rfl := Finset.mem_singleton.mp hx
      rw [force,Equiv.apply_symm_apply]
      exact finish

noncomputable def universalGridEquiv (vb : b.Valid s) (vt : bt.Valid time) :
    {z : W × (Fin (t+1) → Fin (n+1) → Cell A Q) // universalGrid r b bt init ok z.1 z.2} ≃
      accepts init (step (moveOn h) r) (ok ∘ encode) t where
  toFun z := ⟨z.val.1,((universalGrid_iff h r b ht bt init ok vb vt _ _).mp z.property).2⟩
  invFun w := ⟨(w.val,fun x => encode (run (step (moveOn h) r) (init w.val) (ht.numbering x).val)),
    (universalGrid_iff h r b ht bt init ok vb vt _ _).mpr ⟨fun _ => rfl,w.property⟩⟩
  left_inv z := Subtype.ext (Prod.ext rfl (funext fun x =>
    (((universalGrid_iff h r b ht bt init ok vb vt _ _).mp z.property).1 x).symm))
  right_inv _ := rfl

end GraphCounts.Tableau.Tape
