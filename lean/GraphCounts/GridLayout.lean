import GraphCounts.GridCopies
import GraphCounts.ColoredClauses

/-! A concrete six-coordinate layout for the grid and all copy clauses. -/
namespace GraphCounts.Tableau.Tape.GridClause.Layout
open Decode.Row Finset Colored
variable {A Q : Type} [Fintype A] [Fintype Q]

inductive Name (A Q : Type)
  | grid
  | guard (i : Atom A Q)
  | occurrence (i : Atom A Q)
  | src (i : Atom A Q)
  | link (a b : Fin 6)
  deriving Fintype

def schema : Name A Q → Finset ℕ
  | .grid => range 4
  | .guard i => home i ∪ coords i
  | .occurrence i => coords i
  | .src i => home i
  | .link a b => {a.val,b.val}

omit [Fintype A] [Fintype Q] in
theorem bound (j : Name A Q) : schema j ⊆ range 6 := by
  cases j with
  | grid => exact range_mono (by decide : 4 ≤ 6)
  | guard i => exact bounded i
  | occurrence i => exact subset_union_right.trans (bounded i)
  | src i => exact subset_union_left.trans (bounded i)
  | link a b =>
    intro z hz
    simp only [schema,mem_insert,mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact mem_range.mpr a.isLt
    · exact mem_range.mpr b.isLt

variable (start : Q) (accept : Q → Prop) (r : Rule A Q)

def color : Name A Q → Type
  | .grid => {v // allow start accept r v}
  | .guard i => {v // CopyClause.allow (S := home i) v}
  | _ => Bool

noncomputable instance colors (j : Name A Q) : Fintype (color start accept r j) := by
  classical
  cases j <;> unfold color <;> infer_instance

def gridSpec : Spec (color start accept r) schema (Atom A Q) where
  whole := .grid
  part := Name.occurrence
  sub := GridClause.sub
  allow := GridClause.allow start accept r
  label := Equiv.refl _
  bit _ := Equiv.refl _

def part (i : Atom A Q) : Bool ⊕ ↥(home i) → Name A Q
  | .inl false => .src i
  | .inl true => .occurrence i
  | .inr a => .link ⟨a.val,mem_range.mp (bounded i (mem_union_left _ a.property))⟩
      ⟨(place i a).val,mem_range.mp (bounded i (mem_union_right _ (place i a).property))⟩

def copySpec (i : Atom A Q) : Spec (color start accept r) schema (Bool ⊕ ↥(home i)) where
  whole := .guard i
  part := part i
  sub j := by
    have e := CopyClause.sub (place i) j
    rcases j with (_|_) | a <;> exact e
  allow := CopyClause.allow
  label := Equiv.refl _
  bit j := by rcases j with (_|_) | a <;> exact Equiv.refl _

def indices : Option (Atom A Q) → Type
  | none => Atom A Q
  | some i => Bool ⊕ ↥(home i)

instance indexFinite (i : Option (Atom A Q)) : Fintype (indices i) := by
  cases i <;> unfold indices <;> infer_instance

def specs : (i : Option (Atom A Q)) → Spec (color start accept r) schema (indices i)
  | none => gridSpec start accept r
  | some i => copySpec start accept r i

open Decode.Row.Tables Mark.Joint
variable (m : ℕ) [NeZero m]

/-- This counts the grid and copy constraints with the source and link
tables still free. Each link uses the same name across all copy clauses. -/
theorem count_layout :
    let C := color start accept r
    let T := tables C schema bound
    let ps := (univ : Finset (Option (Atom A Q))).toList.flatMap fun i =>
      ((specs start accept r i).compile bound (m := m)).pairs
    let test := fun n u => (T.scheme m).check n u && ps.all (fun p => p.check u)
    ∀ (v : ↥(menuQueries (fun b : Accepted test (groupBudget m 6) =>
        sizes b.val)) → ℕ), (∀ z, v z = GraphCounts.a z.val) →
      (T.layout m).countMenu (fun b : Accepted test (groupBudget m 6) =>
        sizes b.val) (fun b => target b.val) v =
      Nat.card {f : (j : Name A Q) → (↥(schema j) → Fin m) → C j //
        ∀ i, (specs start accept r i).holds f} := by
  intro C T ps test v hv
  simpa only [mem_toList,mem_univ,forall_const] using
    count_specs C schema bound (specs start accept r) univ.toList v hv

theorem queries_bounded :
    let C := color start accept r
    let T := tables C schema bound
    let ps := (univ : Finset (Option (Atom A Q))).toList.flatMap fun i =>
      ((specs start accept r i).compile bound (m := m)).pairs
    let test := fun n u => (T.scheme m).check n u && ps.all (fun p => p.check u)
    (menuQueries (fun b : Accepted test (groupBudget m 6) => sizes b.val)).card ≤
      queryBudget m 6 (Fintype.card (Sigma C)) := by
  intro C T ps test
  exact T.queries_le (fun _ u => ps.all (fun p => p.check u))

end GraphCounts.Tableau.Tape.GridClause.Layout
