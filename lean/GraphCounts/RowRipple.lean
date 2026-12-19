import GraphCounts.WhileMinus

/-! Forward pass of a reusable arithmetic row. Two extra stacks record
the original operands. Their lengths need not be equal. -/
namespace GraphCounts.While.Row
open Multi Binary Arith

inductive Slot | input | y | r | q | tmp | sy | sr | c | out
  deriving Fintype, DecidableEq

abbrev Store := Stacks Slot Bool
abbrev Prog := Code Slot Bool

def bank (x y r q t u v : Word) (c : Bool) : Store
  | .input => x
  | .y => y
  | .r => r
  | .q => q
  | .tmp => t
  | .sy => u
  | .sr => v
  | .c => latch c
  | .out => []

def ready (x y r q : Word) := bank x y r q [] [] [] false

def save : Option Bool → Action Bool
  | some a => .push a
  | none => .idle

def pile (a b : Word) := applyAction (save a[0]?) b

theorem pile_tail (a b : Word) :
    a.tail.reverse ++ pile a b = a.reverse ++ b := by
  cases a <;> simp [pile,save,applyAction]

def runBit (d : Bool) : Act Slot Bool := fun w =>
  let a := (w .r).getD false
  let b := (w .y).getD false
  let c := (w .c).isSome
  fun
    | .r | .y => .pop
    | .tmp => .push (rowBit a b c)
    | .c => change c (flag d a b c)
    | .sy => save (w .y)
    | .sr => save (w .r)
    | _ => .idle

def active : Test Slot Bool := fun w => (w .r).isSome || (w .y).isSome

def forward (d : Bool) : Prog := .loop active (.act (runBit d))

theorem runBit_eq (d : Bool) (x y r q t u v : Word) (c : Bool) :
    let s := bank x y r q t u v c
    update (runBit d (column s 0)) s =
      bank x y.tail r.tail q (rowBit (bit r) (bit y) c::t)
        (pile y u) (pile r v) (flag d (bit r) (bit y) c) := by
  dsimp only
  have e : (column (bank x y r q t u v c) 0 Slot.c).isSome = c := by cases c <;> rfl
  funext i
  cases i <;> simp only [update,runBit,e,bank,change_eq] <;> rfl

theorem forward_aux (d : Bool) (x y r q t u v : Word) (c : Bool) :
    let z := ripple d (align r y) c
    Exec (forward d) (bank x y r q t u v c)
      (bank x [] [] q (z.1.reverse ++ t) (y.reverse ++ u) (r.reverse ++ v) z.2)
      (2 * max r.length y.length + 1) := by
  generalize eq : max r.length y.length = n
  induction n generalizing y r t u v c with
  | zero =>
    have ey : y = [] := List.length_eq_zero_iff.mp (by omega)
    have er : r = [] := List.length_eq_zero_iff.mp (by omega)
    subst y r
    exact Exec.stop (by rfl)
  | succ n ih =>
    obtain ⟨a,b,l⟩ := align_step (x := r) (y := y) (by omega)
    have e : active (column (bank x y r q t u v c) 0) = true := a
    have f := ih y.tail r.tail (rowBit (bit r) (bit y) c::t) (pile y u) (pile r v)
      (flag d (bit r) (bit y) c) (by omega)
    simp only [pile_tail] at f
    have h := Exec.act (runBit d) (bank x y r q t u v c)
    rw [runBit_eq] at h
    simp only [b,ripple,List.reverse_cons,List.append_assoc,List.singleton_append]
    rw [show 2*(n+1)+1 = 1+1+(2*n+1) by omega]
    exact Exec.more e h f

theorem forward_exec (d : Bool) (x y r q : Word) :
    let z := ripple d (align r y) false
    Exec (forward d) (ready x y r q)
      (bank x [] [] q z.1.reverse y.reverse r.reverse z.2)
      (2 * max r.length y.length + 1) := by
  simpa only [List.append_nil] using forward_aux d x y r q [] [] [] false

end GraphCounts.While.Row
