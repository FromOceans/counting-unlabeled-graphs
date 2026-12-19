import GraphCounts.FamilyCombine

/-! A parallel round trip copies a whole bank, preserving arbitrary
pre-existing suffixes in the destination. One pass per direction
suffices even if the source stacks have different depths. -/
namespace GraphCounts.While.Batch
open Multi Binary Call
variable {I : Type}

abbrev Ports (I : Type) := Call.Port I ⊕ (Bool × I)
abbrev Prog (I : Type) := Code (Ports I) Bool
abbrev Data (I : Type) := Stacks I Bool

def state (d : Bool) (x y : Word) (w s t : Data I) : Data (Ports I) :=
  Space.join (frame x y w) (fun k => if k.1 = d then s k.2 else t k.2)

def moveBit (d : Bool) : Act (Ports I) Bool := fun v i => match i with
  | .inl (.inl _) => .idle
  | .inl (.inr i) => if d then Row.save (v (.inr (d,i))) else .idle
  | .inr (b,i) => if b = d then .pop else Row.save (v (.inr (d,i)))

def pushOne (s t : Data I) : Data I := fun i => Row.pile (s i) (t i)
def combine (s t : Data I) : Data I := fun i => (s i).reverse ++ t i
def tail (s : Data I) : Data I := fun i => (s i).tail

theorem moveBit_exec (d : Bool) (x y : Word) (w s t : Data I) :
    Exec (.act (moveBit d)) (state d x y w s t)
      (state d x y (if d then pushOne s w else w) (tail s) (pushOne s t)) 1 := by
  convert Exec.act (moveBit d) (state d x y w s t) using 1
  funext i
  rcases i with ((b|i)|⟨b,i⟩)
  · cases b <;> rfl
  · cases d <;> rfl
  · cases d <;> cases b <;> rfl

theorem combine_tail (s t : Data I) : combine (tail s) (pushOne s t) = combine s t := by
  funext i
  exact Row.pile_tail _ _

theorem combine_empty (t : Data I) : combine (blank I) t = t := rfl

theorem tail_fits {s : Data I} {n : ℕ} (h : Fits s (n+1)) : Fits (tail s) n := by
  intro i
  rw [tail,List.length_tail]
  have := h i
  omega

variable [Fintype I]

def active (d : Bool) : Test (Ports I) Bool := fun v =>
  decide (∃ i : I, (v (.inr (d,i))).isSome = true)

def pass (d : Bool) : Prog I := .loop (active d) (.act (moveBit d))

theorem active_eq (d : Bool) (x y : Word) (w s t : Data I) :
    active d (column (state d x y w s t) 0) = false ↔ s = blank I := by
  simp only [active,decide_eq_false_iff_not,not_exists,column,state,Space.join,Sum.elim_inr,
    if_true]
  constructor
  · intro h
    funext i
    have a := h i
    cases e : s i with
    | nil => rfl
    | cons => simp [e] at a
  · rintro rfl i
    simp [blank]

theorem pass_exec (d : Bool) (x y : Word) (w s t : Data I) (n : ℕ) (h : Fits s n) :
    Within (pass d) (state d x y w s t)
      (state d x y (if d then combine s w else w) (blank I) (combine s t)) (2*n+1) := by
  induction n generalizing w s t with
  | zero =>
    have e : s = blank I := by funext i; exact List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero (h i))
    subst s
    rw [combine_empty,combine_empty,ite_self]
    exact (Exec.stop ((active_eq _ _ _ _ _ _).mpr rfl)).within
  | succ n ih =>
    by_cases e : s = blank I
    · subst s
      rw [combine_empty,combine_empty,ite_self]
      exact (Exec.stop ((active_eq _ _ _ _ _ _).mpr rfl)).within.weaken (by omega)
    have a : active d (column (state d x y w s t) 0) = true :=
      Bool.eq_true_of_not_eq_false (fun z => e ((active_eq _ _ _ _ _ _).mp z))
    have f := ih (if d then pushOne s w else w) (tail s) (pushOne s t) (tail_fits h)
    rw [show 2*(n+1)+1 = 1+1+(2*n+1) by omega]
    refine Within.more a (moveBit_exec _ _ _ _ _ _).within ?_
    cases d <;> simp only [if_true,Bool.false_eq_true,if_false,combine_tail] at f ⊢
    all_goals exact f

end GraphCounts.While.Batch
