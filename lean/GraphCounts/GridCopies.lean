import GraphCounts.GridStorage

/-! All grid atoms read unary or binary storage on the same two reserved
coordinates. Distinct predicates can share a schema. -/
namespace GraphCounts.Tableau.Tape.GridClause
open Finset Decode.Row
variable {A Q : Type} {d : ℕ}

def home : Atom A Q → Finset ℕ
  | .firstTime | .lastTime | .firstPos | .input _ => {4}
  | _ => storage

def unaryPlace (j : ℕ) : ↥({4} : Finset ℕ) ≃ ↥({j} : Finset ℕ) where
  toFun _ := ⟨j,by simp⟩
  invFun _ := ⟨4,by simp⟩
  left_inv x := Subtype.ext (mem_singleton.mp x.property).symm
  right_inv y := Subtype.ext (mem_singleton.mp y.property).symm

def binaryPlace (j k : ℕ) (ne : j ≠ k) : ↥storage ≃ ↥({j,k} : Finset ℕ) where
  toFun a := if a.val = 4 then ⟨j,by simp⟩ else ⟨k,by simp⟩
  invFun a := if a.val = j then ⟨4,by decide⟩ else ⟨5,by decide⟩
  left_inv := by
    rintro ⟨x,h⟩
    simp only [storage,mem_insert,mem_singleton] at h
    rcases h with rfl | rfl <;> simp [Ne.symm ne]
  right_inv := by
    rintro ⟨x,h⟩
    simp only [mem_insert,mem_singleton] at h
    rcases h with rfl | rfl <;> simp [Ne.symm ne]

def place : (i : Atom A Q) → ↥(home i) ≃ ↥(coords i)
  | .firstTime | .lastTime => unaryPlace 0
  | .firstPos | .input _ => unaryPlace 2
  | .nextTime => binaryPlace 0 1 (by decide)
  | .current _ => Read.current.place
  | .source _ => Read.source.place
  | .target _ => Read.target.place
  | .left | .stay | .right => binaryPlace 3 2 (by decide)

theorem separated (i : Atom A Q) : Disjoint (home i) (coords i) := by
  cases i <;> simp only [home,coords] <;> decide

theorem bounded (i : Atom A Q) : home i ∪ coords i ⊆ range 6 := by
  cases i <;> simp only [home,coords] <;> decide

variable (input : Fin (d+1) → A) (rows : Fin (d+1) → Fin (d+1) → Cell A Q)
variable (b : Markers (d+1))

open scoped Classical in
noncomputable def original : (i : Atom A Q) → (↥(home i) → Fin (d+1)) → Bool
  | .firstTime, x | .firstPos, x => decide (x ⟨4,by simp [home]⟩ ∈ b.first)
  | .lastTime, x => decide (x ⟨4,by simp [home]⟩ ∈ b.last)
  | .input a, x => decide (a = input (x ⟨4,by simp [home]⟩))
  | .nextTime, x => decide ((x ⟨4,by simp [home,storage]⟩,x ⟨5,by simp [home,storage]⟩) ∈ b.succ)
  | .current c, x | .source c, x | .target c, x => stored rows c x
  | .left, x => decide (b.move .left (x ⟨4,by simp [home,storage]⟩) (x ⟨5,by simp [home,storage]⟩))
  | .stay, x => decide (b.move .stay (x ⟨4,by simp [home,storage]⟩) (x ⟨5,by simp [home,storage]⟩))
  | .right, x => decide (b.move .right (x ⟨4,by simp [home,storage]⟩) (x ⟨5,by simp [home,storage]⟩))

theorem original_eq (i : Atom A Q) (x : ↥(coords i) → Fin (d+1)) :
    atom input rows b i x = original input rows b i (x ∘ place i) := by
  cases i <;> rfl

variable (L : Links (d+1) 5) (base : Role 5) (role : ℕ → Role 5)

noncomputable def sourceTable (i : Atom A Q) :=
  transported L base role home (original input rows b) i

theorem copies_iff (candidate : (i : Atom A Q) → (↥(coords i) → Fin (d+1)) → Bool) :
    (∀ i, copyGuard L role (place i) (sourceTable input rows b L base role i) (candidate i)) ↔
      candidate = transported L base role coords (atom input rows b) := by
  have good (i : Atom A Q) : copyGuard L role (place i) (sourceTable input rows b L base role i)
      (transported L base role coords (atom input rows b) i) := by
    unfold transported
    simp only [original_eq]
    exact transported_copy L base role (place i) (original input rows b i)
  constructor
  · intro h
    funext i
    exact (unique_copy L role (place i) _).unique (h i) (good i)
  · rintro rfl
    exact good

theorem grid_iff_copies (start : Q) (accept : Q → Prop) (r : Rule A Q) :
    boundaryGrid id start accept r b b input rows ↔
      ∃! z : ((i : Atom A Q) → (↥(coords i) → Fin (d+1)) → Bool) ×
          ((↥(range 4) → Fin (d+1)) → {v // allow start accept r v}),
        (∀ i, copyGuard L role (place i) (sourceTable input rows b L base role i) (z.1 i)) ∧
        (restriction (range 4) coords sub).Consistent z.1 (allow start accept r) z.2 := by
  rw [linked_grid_iff base role L]
  simp only [copies_iff]
  constructor
  · rintro ⟨f,hf,unique⟩
    refine ⟨(_,f),⟨rfl,hf⟩,?_⟩
    rintro ⟨g,l⟩ ⟨e,hl⟩
    change g = _ at e
    subst g
    exact Prod.ext rfl (unique l hl)
  · rintro ⟨⟨g,l⟩,⟨e,hl⟩,unique⟩
    change g = _ at e
    subst g
    exact ⟨l,hl,fun f hf => congrArg Prod.snd (unique (_,f) ⟨rfl,hf⟩)⟩

end GraphCounts.Tableau.Tape.GridClause
