import GraphCounts.TapeBoundary
import GraphCounts.TruthCells

/-! A four-coordinate Boolean clause for all bounded tape checks.
Coordinates 0,1 denote times and 2,3 denote destination and source. -/
namespace GraphCounts.Tableau.Tape.GridClause
open Decode.Row Finset
variable {A Q : Type} {d : ℕ}

inductive Atom (A Q : Type)
  | firstTime | lastTime | nextTime | firstPos
  | input (a : A)
  | current (c : Cell A Q)
  | source (c : Cell A Q)
  | target (c : Cell A Q)
  | left | stay | right
  deriving Fintype

def coords : Atom A Q → Finset ℕ
  | .firstTime | .lastTime => {0}
  | .nextTime => {0,1}
  | .firstPos | .input _ => {2}
  | .current _ => {0,2}
  | .source _ => {0,3}
  | .target _ => {1,2}
  | .left | .stay | .right => {3,2}

theorem sub (i : Atom A Q) : coords i ⊆ range 4 := by cases i <;> simp only [coords] <;> decide

def moveBit (v : Atom A Q → Bool) : Direction → Bool
  | .left => v .left
  | .stay => v .stay
  | .right => v .right

def allow (start : Q) (accept : Q → Prop) (r : Rule A Q) (v : Atom A Q → Bool) :=
  (∀ c, v (.current c) = true → v .firstTime = true →
    v (.input c.1) = true ∧ (v .firstPos = true → c.2 = some start) ∧
      (v .firstPos ≠ true → c.2 = none)) ∧
  (∀ c q, v (.current c) = true → v .lastTime = true → c.2 = some q → accept q) ∧
  (v .nextTime = true →
    (∀ c e, v (.current c) = true → v (.target e) = true →
      e.1 = c.2.elim c.1 (fun q => r.write q c.1)) ∧
    ∀ c e q, v (.source c) = true → v (.target e) = true → c.2 = some q →
      (moveBit v (r.move q c.1) = true → e.2 = some (r.state q c.1)) ∧
      (moveBit v (r.move q c.1) ≠ true → e.2 = none))

variable (input : Fin (d+1) → A) (rows : Fin (d+1) → Fin (d+1) → Cell A Q)
variable (b : Markers (d+1))

open scoped Classical in
noncomputable def atom : (i : Atom A Q) → (↥(coords i) → Fin (d+1)) → Bool
  | .firstTime, u => decide (u ⟨0,by simp [coords]⟩ ∈ b.first)
  | .lastTime, u => decide (u ⟨0,by simp [coords]⟩ ∈ b.last)
  | .nextTime, u => decide ((u ⟨0,by simp [coords]⟩,u ⟨1,by simp [coords]⟩) ∈ b.succ)
  | .firstPos, u => decide (u ⟨2,by simp [coords]⟩ ∈ b.first)
  | .input a, u => decide (a = input (u ⟨2,by simp [coords]⟩))
  | .current c, u => decide (c = rows (u ⟨0,by simp [coords]⟩) (u ⟨2,by simp [coords]⟩))
  | .source c, u => decide (c = rows (u ⟨0,by simp [coords]⟩) (u ⟨3,by simp [coords]⟩))
  | .target c, u => decide (c = rows (u ⟨1,by simp [coords]⟩) (u ⟨2,by simp [coords]⟩))
  | .left, u => decide (b.move .left (u ⟨3,by simp [coords]⟩) (u ⟨2,by simp [coords]⟩))
  | .stay, u => decide (b.move .stay (u ⟨3,by simp [coords]⟩) (u ⟨2,by simp [coords]⟩))
  | .right, u => decide (b.move .right (u ⟨3,by simp [coords]⟩) (u ⟨2,by simp [coords]⟩))

variable (start : Q) (accept : Q → Prop) (r : Rule A Q)

theorem projected_iff :
    (∀ u, allow start accept r ((restriction (range 4) coords sub).truth (atom input rows b) u)) ↔
      boundaryGrid id start accept r b b input rows := by
  have mv (u : ↥(range 4) → Fin (d+1)) (dir : Direction) :
      moveBit ((restriction (range 4) coords sub).truth (atom input rows b) u) dir = true ↔
      b.move dir (u ⟨3,by decide⟩) (u ⟨2,by decide⟩) := by
    cases dir <;> simp [moveBit,Projection.truth,restriction,atom]
  simp only [allow,Ne,mv]
  simp only [Projection.truth,restriction,atom,decide_eq_true_eq]
  let row (i j x y : Fin (d+1)) : ↥(range 4) → Fin (d+1) :=
    fun a => if a.val = 0 then i else if a.val = 1 then j else if a.val = 2 then x else y
  constructor
  · intro h
    refine ⟨fun i hi x => (h (row i i x x)).1 _ rfl hi,?_,?_⟩
    · intro i j ij
      exact ⟨fun x => ((h (row i j x x)).2.2 ij).1 _ _ rfl rfl,
        fun y q e x => ((h (row i j x y)).2.2 ij).2 _ _ q rfl rfl e⟩
    · intro i hi x q e
      exact (h (row i i x x)).2.1 _ q rfl hi e
  · rintro ⟨init,tr,fin⟩ u
    refine ⟨?_,?_,?_⟩
    · intro c hc hi
      rw [hc]
      exact init _ hi _
    · intro c q hc hi e
      rw [hc] at e
      exact fin _ hi _ q e
    · intro ij
      constructor
      · intro c a hc ha
        rw [hc,ha]
        exact (tr _ _ ij).1 _
      · intro c a q hc ha e
        rw [hc] at e
        rw [hc,ha]
        exact (tr _ _ ij).2 _ q e _

theorem unique_extension :
    boundaryGrid id start accept r b b input rows ↔
      ∃! f : (↥(range 4) → Fin (d+1)) → {v // allow start accept r v},
        (restriction (range 4) coords sub).Consistent (atom input rows b) (allow start accept r) f := by
  rw [← Projection.unique_extension,projected_iff]

end GraphCounts.Tableau.Tape.GridClause
