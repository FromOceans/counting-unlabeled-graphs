import GraphCounts.ManyTape

/-! Three simultaneous stack rounds per multitape step. First remove
the old head and any left neighbor to be promoted, then place the written
symbol, then restore the promoted neighbor. -/
namespace GraphCounts.Many
variable {I A Q : Type}

abbrev Sides (I : Type) := I × Bool

def split (z : I → Zipper A) : Multi.Stacks (Sides I) A :=
  fun i => if i.2 then (z i.1).right else (z i.1).left

def remove (d : I → Move) : Multi.Command (Sides I) A :=
  fun i => if i.2 then .pop else match d i.1 with
    | .left => .pop
    | _ => .idle

def place (d : I → Move) (w : I → A) : Multi.Command (Sides I) A :=
  fun i => match d i.1 with
    | .right => if i.2 then .idle else .push (w i.1)
    | _ => if i.2 then .push (w i.1) else .idle

def promote (d : I → Move) (l : I → A) : Multi.Command (Sides I) A :=
  fun i => match d i.1 with
    | .left => if i.2 then .push (l i.1) else .idle
    | _ => .idle

def neighbor (blank : A) (z : I → Zipper A) := fun i => atList blank (z i).left 0

theorem rounds (blank : A) (d : I → Move) (w : I → A) (z : I → Zipper A) :
    Multi.update (promote d (neighbor blank z))
      (Multi.update (place d w) (Multi.update (remove d) (split z))) =
    split (fun i => slide blank (w i) (z i) (d i)) := by
  funext i
  obtain ⟨i,b⟩ := i
  cases b <;> cases e : d i <;>
    simp [Multi.update,Multi.applyAction,split,slide,promote,place,remove,e,neighbor]

def read (blank : A) (v : Multi.Column (Sides I) A) (side : Bool) :=
  fun i => (v (i,side)).getD blank

theorem tops_eq (M : Machine I A Q) (z : I → Zipper A) :
    read M.blank (Multi.column (split z) 0) true = tops M z := rfl

theorem neighbor_eq (blank : A) (z : I → Zipper A) :
    read blank (Multi.column (split z) 0) false = neighbor blank z := rfl

open scoped Classical
noncomputable section
inductive Phase (I A Q : Type) where
  | ready (q : Q)
  | second (q : Q) (d : I → Move) (w l : I → A)
  | third (q : Q) (d : I → Move) (l : I → A)
  deriving Fintype

end
end GraphCounts.Many
