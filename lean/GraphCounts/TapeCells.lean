import GraphCounts.OrderedRuns

/-! Single-head tape transitions checked on cell labels, with explicit boundary
movement supplied by the tape geometry. -/
namespace GraphCounts.Tableau.Tape
variable {P A Q W : Type} [DecidableEq P]

inductive Direction | left | stay | right

structure Config (P A Q : Type) where
  tape : P → A
  head : P
  state : Q

abbrev Cell (A Q : Type) := A × Option Q

def encode (c : Config P A Q) (x : P) : Cell A Q :=
  (c.tape x, if x = c.head then some c.state else none)

theorem encode_injective : Function.Injective (encode (P := P) (A := A) (Q := Q)) := by
  intro c d eq
  have tape : c.tape = d.tape := funext fun x => congrArg Prod.fst (congrFun eq x)
  have h := congrArg Prod.snd (congrFun eq c.head)
  by_cases e : c.head = d.head
  · have st : c.state = d.state := by simpa [encode,e] using h
    cases c; cases d; congr
  · simp [encode,e] at h

structure Rule (A Q : Type) where
  write : Q → A → A
  move : Q → A → Direction
  state : Q → A → Q

variable (go : Direction → P → P) (r : Rule A Q)

def step (c : Config P A Q) : Config P A Q where
  tape x := if x = c.head then r.write c.state (c.tape c.head) else c.tape x
  head := go (r.move c.state (c.tape c.head)) c.head
  state := r.state c.state (c.tape c.head)

/-- Each symbol update reads only its old cell. A state arrives exactly from
a predecessor cell whose transition moves to this position. -/
def localStep (old new : P → Cell A Q) :=
  (∀ x, (new x).1 = ((old x).2.elim (old x).1 (fun q => r.write q (old x).1))) ∧
  ∀ x q', (new x).2 = some q' ↔ ∃ y q, (old y).2 = some q ∧
    go (r.move q (old y).1) y = x ∧ r.state q (old y).1 = q'

theorem local_iff (c : Config P A Q) (new : P → Cell A Q) :
    localStep go r (encode c) new ↔ new = encode (step go r c) := by
  have incoming (x : P) (q' : Q) :
      (∃ y q, (encode c y).2 = some q ∧ go (r.move q (encode c y).1) y = x ∧
        r.state q (encode c y).1 = q') ↔ (encode (step go r c) x).2 = some q' := by
    constructor
    · rintro ⟨y,q,h,move,st⟩
      by_cases e : y = c.head
      · subst y
        have eq : c.state = q := by simpa [encode] using h
        subst q
        simpa [encode,step,move.symm] using st
      · simp [encode,e] at h
    · intro h
      by_cases e : x = (step go r c).head
      · refine ⟨c.head,c.state,by simp [encode],e.symm,?_⟩
        simpa [encode,e,step] using h
      · simp [encode,e] at h
  have symb (x : P) : ((encode c x).2.elim (encode c x).1 (fun q => r.write q (encode c x).1)) =
      (encode (step go r c) x).1 := by
    by_cases e : x = c.head <;> simp [encode,step,e]
  constructor
  · rintro ⟨hs,hq⟩
    funext x
    apply Prod.ext ((hs x).trans (symb x))
    have eq (q') := (hq x q').trans (incoming x q')
    cases a : (new x).2 with
    | some q => exact a ▸ ((eq q).mp a).symm
    | none =>
      cases b : (encode (step go r c) x).2 with
      | none => rfl
      | some q => simp [a] at eq; exact False.elim (eq q b)
  · rintro rfl
    exact ⟨fun x => (symb x).symm,fun x q => (incoming x q).symm⟩

variable (init : W → Config P A Q) (ok : (P → Cell A Q) → Prop) (t : ℕ)

def legalCells (w : W) (rows : Fin (t+1) → P → Cell A Q) :=
  rows 0 = encode (init w) ∧
    (∀ i : Fin t, localStep go r (rows i.castSucc) (rows i.succ)) ∧ ok (rows (Fin.last t))

theorem forced_cells (w : W) (rows : Fin (t+1) → P → Cell A Q)
    (h : legalCells go r init ok t w rows) (i : Fin (t+1)) :
    rows i = encode (run (step go r) (init w) i.val) := by
  induction i using Fin.induction with
  | zero => exact h.1
  | succ i ih =>
    have tr := h.2.1 i
    rw [ih] at tr
    exact (local_iff go r _ _).mp tr

/-- Validity of the initial row suffices; no global single-head axiom
is imposed on later cell rows. -/
def cellRunEquiv :
    {z : W × (Fin (t+1) → P → Cell A Q) // legalCells go r init ok t z.1 z.2} ≃
      accepts init (step go r) (ok ∘ encode) t where
  toFun z := ⟨z.val.1,by
    have hf := z.property.2.2
    rw [forced_cells go r init ok t _ _ z.property (Fin.last t)] at hf
    exact hf⟩
  invFun w := ⟨(w.val,fun i => encode (run (step go r) (init w.val) i.val)),rfl,
    fun _ => (local_iff go r _ _).mpr rfl,w.property⟩
  left_inv z := Subtype.ext (Prod.ext rfl (funext fun i =>
    (forced_cells go r init ok t _ _ z.property i).symm))
  right_inv _ := rfl

end GraphCounts.Tableau.Tape
