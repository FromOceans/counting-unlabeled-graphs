import GraphCounts.MultiStack

/-! One tape column per stack depth. A live flag delimits the current
working region. The return sweep stops at the origin flag. -/
namespace GraphCounts.Multi
open scoped Classical
noncomputable section
open Tableau.Tape GridClause.Layout.Joint.Source.Certificate
variable {I A Q : Type}

structure Symbol (I A : Type) where
  raw : Track
  live : Bool
  origin : Bool
  col : Column I A
  deriving Fintype

inductive Mode (I A Q : Type) where
  | ready (q : Q)
  | down (q : Q) (u : Command I A) (first : Bool) (prev : Column I A)
  | up (q : Q) (u : Command I A) (right : Column I A)
  deriving Fintype

abbrev TapeState (I A Q : Type) := Config ℕ (Symbol I A) (Mode I A Q)

def write : Mode I A Q → Symbol I A → Symbol I A
  | .ready _,a => a
  | .down _ u first prev,a => ⟨a.raw,true,first,descend u first prev a.col⟩
  | .up _ u right,a => {a with origin := false, col := ascend u a.col right}

def move : Mode I A Q → Symbol I A → Direction
  | .ready _,_ => .stay
  | .down ..,a => if a.live then .right else .stay
  | .up ..,a => if a.origin then .stay else .left

def changeMode (M : Machine I A Q) : Mode I A Q → Symbol I A → Mode I A Q
  | .ready q,a =>
    if M.done q then .ready q else
      .down (M.next q a.col) (M.cmd q a.col) true a.col
  | .down q u _ _,a =>
    if a.live then .down q u false a.col else .up q u (fun _ => none)
  | .up q u _,a => if a.origin then .ready q else .up q u a.col

def rule (M : Machine I A Q) : Rule (Symbol I A) (Mode I A Q) :=
  ⟨write,move,changeMode M⟩

def halts (M : Machine I A Q) : Mode I A Q → Prop
  | .ready q => M.done q = true
  | _ => False

def accepts (M : Machine I A Q) : Mode I A Q → Prop
  | .ready q => M.accept q = true
  | _ => False

theorem absorbing (M : Machine I A Q) : Absorbing (rule M) (halts M) := by
  intro q h a
  cases q with
  | ready q => simp only [rule,changeMode,if_pos (show M.done q = true from h)]
  | down | up => exact False.elim h

def tick (M : Machine I A Q) := Tableau.Tape.step shift (rule M)

def track (raw : ℕ → Track) (b : ℕ) (s : Stacks I A) (i : ℕ) : Symbol I A :=
  ⟨raw i,decide (i < b),false,column s i⟩

def home (raw : ℕ → Track) (b : ℕ) (s : State I A Q) : TapeState I A Q :=
  ⟨track raw b s.data,0,.ready s.control⟩

end
end GraphCounts.Multi
