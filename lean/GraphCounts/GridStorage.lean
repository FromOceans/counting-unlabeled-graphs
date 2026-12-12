import GraphCounts.CopyClause

/-! Store each cell predicate on coordinates 4,5. The three reads of a grid
cell use ordered coordinate pairs from 0 through 3. -/
namespace GraphCounts.Tableau.Tape.GridClause
open Finset Decode.Row
variable {A Q : Type} {d : ℕ}

inductive Read | current | source | target
  deriving DecidableEq, Fintype

def Read.time : Read → ℕ | .target => 1 | _ => 0
def Read.pos : Read → ℕ | .source => 3 | _ => 2
def Read.schema (i : Read) : Finset ℕ := {i.time,i.pos}
def storage : Finset ℕ := {4,5}

def Read.place (i : Read) : ↥storage ≃ ↥i.schema where
  toFun a := if a.val = 4 then ⟨i.time,by simp [schema]⟩ else ⟨i.pos,by simp [schema]⟩
  invFun a := if a.val = i.time then ⟨4,by decide⟩ else ⟨5,by decide⟩
  left_inv := by cases i <;> decide
  right_inv := by cases i <;> decide

theorem Read.disjoint (i : Read) : Disjoint storage i.schema := by cases i <;> decide
theorem Read.bound (i : Read) : storage ∪ i.schema ⊆ range 6 := by cases i <;> decide

variable (rows : Fin (d+1) → Fin (d+1) → Cell A Q) (c : Cell A Q)

open scoped Classical in
noncomputable def stored (x : ↥storage → Fin (d+1)) :=
  decide (c = rows (x ⟨4,by decide⟩) (x ⟨5,by decide⟩))

def Read.name (i : Read) (v : Cell A Q) : Atom A Q :=
  match i with
  | .current => .current v
  | .source => .source v
  | .target => .target v

theorem Read.schema_eq (i : Read) : coords (i.name c) = i.schema := by cases i <;> rfl

variable (input : Fin (d+1) → A) (b : Markers (d+1))

noncomputable def readAt (i : Read) (x : ↥i.schema → Fin (d+1)) :=
  atom input rows b (i.name c) (fun a => x ⟨a.val,by rw [← i.schema_eq c]; exact a.property⟩)

theorem readAt_eq (i : Read) (x : ↥i.schema → Fin (d+1)) :
    readAt rows c input b i x = stored rows c (x ∘ i.place) := by
  cases i <;> rfl

variable (L : Links (d+1) 5) (base : Role 5) (role : ℕ → Role 5)

theorem shared_read (i : Read) :
    copyGuard L role i.place
      (fun x => stored rows c ((renameRow L base role storage).symm x))
      (fun y => readAt rows c input b i ((renameRow L base role i.schema).symm y)) := by
  simp only [readAt_eq]
  exact transported_copy L base role i.place (stored rows c)

/-- The six-coordinate layout supports all reads of every cell predicate.
Each candidate family passes its conflict tests exactly when it is the
family obtained by reading the original grid. -/
theorem reads_iff_scores
    (candidate : (i : Read) → (↥i.schema → Fin (d+1)) → Bool) :
    let hm := common_ge (d+1) 6
    let f := fun x => stored rows c ((renameRow L base role storage).symm x)
    (∀ i : Read, ∃! label : (↥(storage ∪ i.schema) → Fin (d+1)) →
        {v // CopyClause.allow (S := storage) v}, ∀ v a,
      Decode.G (encoded (labelAt hm) (storage ∪ i.schema)
          (truthCell _ CopyClause.allow label v) (extendRow _))
        (encoded (labelAt hm) (CopyClause.coords i.place a)
          (opposite (CopyClause.coords i.place) (CopyClause.atom i.place L role f (candidate i))
            a (v.val a)) (extendRow _)) /
        floorProduct (fun j => (searchBand (commonRadius (d+1) 6) (d+1) j).1)
          (CopyClause.coords i.place a) = 0) ↔
      candidate = fun i y => readAt rows c input b i ((renameRow L base role i.schema).symm y) := by
  intro hm f
  have test (i : Read) := CopyClause.scores_iff i.place L role f (candidate i)
    ((card_le_card i.bound).trans (card_range 6).le) i.disjoint
  constructor
  · intro h
    funext i
    exact (unique_copy L role i.place f).unique ((test i).mpr (h i))
      (shared_read rows c input b L base role i)
  · intro e i
    apply (test i).mp
    rw [e]
    exact shared_read rows c input b L base role i

end GraphCounts.Tableau.Tape.GridClause
