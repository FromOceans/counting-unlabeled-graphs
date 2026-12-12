import GraphCounts.UniversalSteps

/-! Read a witness tape at time zero and test the final control state by
universal cell conditions. -/
namespace GraphCounts.Tableau.Tape
variable {A Q W : Type} {n t : ℕ} {s : Binary (n+1)} (h : StrictOrderTable s)
variable (input : W → Fin (n+1) → A) (start : Q) (accept : Q → Prop)

noncomputable def startConfig (w : W) : Config (Fin (n+1)) A Q :=
  ⟨input w,h.numbering.symm 0,start⟩

def initialCells (b : Markers (n+1)) (w : W) (row : Fin (n+1) → Cell A Q) :=
  ∀ x, (row x).1 = input w x ∧
    (x ∈ b.first → (row x).2 = some start) ∧ (x ∉ b.first → (row x).2 = none)

theorem initialCells_iff {b : Markers (n+1)} (vb : b.Valid s) (w : W) (row) :
    initialCells input start b w row ↔ row = encode (startConfig h input start w) := by
  rw [(markers_valid_iff h b).mp vb]
  simp only [initialCells,markers,Finset.mem_singleton]
  constructor
  · intro e
    funext x
    apply Prod.ext (e x).1
    by_cases a : x = h.numbering.symm 0
    · simpa [encode,startConfig,a] using (e x).2.1 a
    · simpa [encode,startConfig,a] using (e x).2.2 a
  · rintro rfl x
    exact ⟨rfl,fun a => by simp [encode,startConfig,a],fun a => by simp [encode,startConfig,a]⟩

def finalCells {P : Type} (row : P → Cell A Q) :=
  ∀ x q, (row x).2 = some q → accept q

theorem finalCells_encode {P : Type} [DecidableEq P] (c : Config P A Q) :
    finalCells accept (encode c) ↔ accept c.state := by
  constructor
  · intro f
    exact f c.head c.state (by simp [encode])
  · intro ok x q eq
    by_cases e : x = c.head
    · have st : c.state = q := by simpa [encode,e] using eq
      exact st ▸ ok
    · simp [encode,e] at eq

variable {time : Binary (t+1)} (ht : StrictOrderTable time)
variable (r : Rule A Q) (b : Markers (n+1)) (bt : Markers (t+1))

def boundaryGrid (w : W) (rows : Fin (t+1) → Fin (n+1) → Cell A Q) :=
  (∀ x ∈ bt.first, initialCells input start b w (rows x)) ∧
  (∀ x y, (x,y) ∈ bt.succ → universalStep r b (rows x) (rows y)) ∧
  ∀ x ∈ bt.last, finalCells accept (rows x)

noncomputable def boundaryGridEquiv (vb : b.Valid s) (vt : bt.Valid time) :
    {z : W × (Fin (t+1) → Fin (n+1) → Cell A Q) //
      boundaryGrid input start accept r b bt z.1 z.2} ≃
    accepts (startConfig h input start) (step (moveOn h) r)
      (fun c => accept c.state) t := by
  apply Equiv.trans _ ((universalGridEquiv h r b ht bt (startConfig h input start)
    (finalCells accept) vb vt).trans _)
  · apply Equiv.subtypeEquivRight
    intro z
    simp only [boundaryGrid,universalGrid,initialCells_iff h input start vb]
  · apply Equiv.subtypeEquivRight
    intro w
    exact finalCells_encode accept _

end GraphCounts.Tableau.Tape
