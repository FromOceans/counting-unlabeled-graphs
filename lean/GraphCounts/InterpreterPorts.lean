import GraphCounts.WriteOperand
import GraphCounts.StackArithmetic

/-! Eleven stacks suffice for the interpreter. The arithmetic bank is
reused as scratch space during argument loads and result writes. -/
namespace GraphCounts.While.VM
open Multi Binary Stack

abbrev Port := Bool ⊕ Row.Slot
abbrev State := Stacks Port Bool
abbrev Prog := Code Port Bool

def bank (p s : Word) (z : Row.Store) : State
  | .inl false => p
  | .inl true => s
  | .inr i => z i

def clean (p s : Word) := bank p s (Row.start [] [])

def alu : Wiring Row.Slot Port where
  pick := Sum.inr
  route
    | .inl _ => none
    | .inr i => some i
  left _ := rfl
  right j i e := by cases j <;> simp_all

inductive Dest | x | y | out

def target : Dest → Row.Slot
  | .x => .r
  | .y => .y
  | .out => .out

def io (d : Dest) : Wiring Reader.Lane Port where
  pick
    | .pc => .inl false
    | .mem => .inl true
    | .buf => .inr .tmp
    | .mirror => .inr .sy
    | .out => .inr (target d)
  route
    | .inl false => some .pc
    | .inl true => some .mem
    | .inr .tmp => some .buf
    | .inr .sy => some .mirror
    | .inr i => if i = target d then some .out else none
  left i := by cases i <;> cases d <;> rfl
  right j i e := by
    rcases j with (b|j)
    · cases b <;> cases i <;> first | rfl | cases e
    · cases j <;> cases d <;> cases i <;> first | rfl | cases e

theorem first_exec (a : Arg) (s : Store) (p : Word) :
    Exec ((io .x).lift Reader.operand) (clean (a.pack ++ p) (storeBits s))
      (bank p (storeBits s) (Row.start (a.read s) [])) (Reader.readTime a s) := by
  refine Wiring.call _ (Reader.operand_exec a s p) ?_ ?_
  · funext i; cases i <;> rfl
  · funext i; rcases i with (b|i)
    · cases b <;> rfl
    · cases i <;> rfl

theorem second_exec (a : Arg) (s : Store) (p x : Word) :
    Exec ((io .y).lift Reader.operand) (bank (a.pack ++ p) (storeBits s) (Row.start x []))
      (bank p (storeBits s) (Row.start x (a.read s))) (Reader.readTime a s) := by
  refine Wiring.call _ (Reader.operand_exec a s p) ?_ ?_
  · funext i; cases i <;> rfl
  · funext i; rcases i with (b|i)
    · cases b <;> rfl
    · cases i <;> rfl

theorem alu_exec (o : Arithmetic.Op) (p s x y : Word) :
    Exec (alu.lift (Row.gate o)) (bank p s (Row.start x y))
      (bank p s (Row.output (Binary.run o x y))) (Row.time o x y) := by
  rw [Binary.run_val]
  refine Wiring.call _ (Row.gate_exec o x y) ?_ ?_
  · rfl
  · funext i; rcases i with (b|i)
    · cases b <;> rfl
    · rfl

theorem save_exec (p s x : Word) :
    Exec ((io .out).lift Reader.write) (bank p s (Row.output x))
      (clean p (payload x ++ s)) (6*x.length+5) := by
  refine Wiring.call _ (Reader.write_exec p s x) ?_ ?_
  · funext i; cases i <;> rfl
  · funext i; rcases i with (b|i)
    · cases b <;> rfl
    · cases i <;> rfl

end GraphCounts.While.VM
