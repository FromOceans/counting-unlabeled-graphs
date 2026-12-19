import GraphCounts.WhileTape

/-! Five Boolean stacks for two operands, a reversed temporary result,
a one-bit carry or borrow, and the canonical output. -/
namespace GraphCounts.While.Arith
open Multi Binary

inductive Port | x | y | tmp | carry | out
  deriving Fintype, DecidableEq

abbrev Data := Stacks Port Bool
abbrev Program := Code Port Bool

def latch (c : Bool) : Word := if c then [true] else []

def data (x y t : Word) (c : Bool) (o : Word) : Data
  | .x => x
  | .y => y
  | .tmp => t
  | .carry => latch c
  | .out => o

def bit (x : Word) := x[0]?.getD false

def live : Test Port Bool := fun v => (v .x).isSome || (v .y).isSome

def change (old new : Bool) : Action Bool :=
  if new then (if old then .idle else .push true) else .pop

theorem change_eq (a b : Bool) : applyAction (change a b) (latch a) = latch b := by
  cases a <;> cases b <;> rfl

def tick (sub : Bool) : Act Port Bool := fun v =>
  let a := (v .x).getD false
  let b := (v .y).getD false
  let c := (v .carry).isSome
  fun
    | .x | .y => .pop
    | .tmp => .push (rowBit a b c)
    | .carry => change c (flag sub a b c)
    | .out => .idle

def loopBits (sub : Bool) : Program := .loop live (.act (tick sub))

theorem carry_eq (x y t : Word) (c : Bool) (o : Word) :
    ((column (data x y t c o) 0) Port.carry).isSome = c := by cases c <;> rfl

theorem tick_eq (sub : Bool) (x y t : Word) (c : Bool) (o : Word) :
    update (tick sub (column (data x y t c o) 0)) (data x y t c o) =
      data x.tail y.tail (rowBit (bit x) (bit y) c::t) (flag sub (bit x) (bit y) c) o := by
  funext i
  cases i <;> simp only [update,tick,carry_eq,data,change_eq] <;> rfl

theorem align_step {x y : Word} (h : 0 < max x.length y.length) :
    live (column (data x y [] false []) 0) = true ∧
    align x y = (bit x,bit y)::align x.tail y.tail ∧
    max x.tail.length y.tail.length + 1 = max x.length y.length := by
  cases x <;> cases y <;> simp [align,bit,live,column,data] at h ⊢
  rename_i a l
  cases l <;> rfl

end GraphCounts.While.Arith
