import GraphCounts.SerialChecks

/-! A finite-control machine with a fixed family of stacks. Each transition
observes all top symbols and performs one action per stack simultaneously.
Popping an empty stack leaves it empty. -/
namespace GraphCounts.Multi
variable {I A Q : Type}

inductive Action (A : Type) where
  | idle
  | push (a : A)
  | pop
  deriving Fintype

def applyAction : Action A → List A → List A
  | .idle,l => l
  | .push a,l => a::l
  | .pop,l => l.tail

abbrev Column (I A : Type) := I → Option A
abbrev Command (I A : Type) := I → Action A
abbrev Stacks (I A : Type) := I → List A

structure Machine (I A Q : Type) where
  next : Q → Column I A → Q
  cmd : Q → Column I A → Command I A
  done : Q → Bool
  accept : Q → Bool

structure State (I A Q : Type) where
  control : Q
  data : Stacks I A

def column (s : Stacks I A) (i : ℕ) : Column I A := fun j => (s j)[i]?
def update (u : Command I A) (s : Stacks I A) : Stacks I A :=
  fun j => applyAction (u j) (s j)

def advance (M : Machine I A Q) (s : State I A Q) : State I A Q :=
  let v := column s.data 0
  if M.done s.control then s else
    ⟨M.next s.control v,update (M.cmd s.control v) s.data⟩

def Fits (s : Stacks I A) (b : ℕ) := ∀ j, (s j).length ≤ b

theorem update_fits {s : Stacks I A} {b : ℕ} (h : Fits s b) (u : Command I A) :
    Fits (update u s) (b+1) := by
  intro j
  have a := h j
  unfold update
  cases u j <;> simp only [applyAction,List.length_cons,List.length_tail] <;> omega

theorem empty_column {s : Stacks I A} {b i : ℕ} (h : Fits s b) (hi : b ≤ i) :
    column s i = fun _ => none := by
  funext j
  exact List.getElem?_eq_none ((h j).trans hi)

def descend (u : Command I A) (first : Bool) (prev now : Column I A) : Column I A :=
  fun j => match u j with
  | .push a => if first then some a else prev j
  | _ => now j

def ascend (u : Command I A) (now right : Column I A) : Column I A :=
  fun j => match u j with
  | .pop => right j
  | _ => now j

def middle (u : Command I A) (s : Stacks I A) (i : ℕ) :=
  descend u (decide (i = 0)) (column s (i-1)) (column s i)

theorem two_pass (u : Command I A) (s : Stacks I A) (i : ℕ) :
    ascend u (middle u s i) (middle u s (i+1)) = column (update u s) i := by
  funext j
  unfold ascend middle descend column update
  cases u j <;> cases i <;> simp [applyAction,List.getElem?_tail]

theorem middle_empty {s : Stacks I A} {b i : ℕ} (h : Fits s b) (hi : b < i)
    (u : Command I A) : middle u s i = fun _ => none := by
  unfold middle
  rw [empty_column h (show b ≤ i-1 by omega),empty_column h hi.le]
  funext j
  unfold descend
  cases u j <;> simp [show i ≠ 0 by omega]

end GraphCounts.Multi
