import GraphCounts.TapeArithmetic

/-! Execute the dispatch function, checking termination, every scratch
stack and the canonical result at the exact predicted step. -/
namespace GraphCounts.While.Row
open Binary Arithmetic

private def slots : List Slot := [.input,.y,.r,.q,.tmp,.sy,.sr,.c,.out]

-- Materialize all nine stacks between ticks to avoid repeatedly
-- evaluating a growing chain of functions during the executable test.
private abbrev Image := Word × Word × Word × Word × Word × Word × Word × Word × Word

@[noinline] private def freeze (s : Store) : Image :=
  (s .input,s .y,s .r,s .q,s .tmp,s .sy,s .sr,s .c,s .out)

private def thaw (z : Image) : Store :=
  let (a,b,c,d,e,f,g,h,i) := z
  fun
    | .input => a
    | .y => b
    | .r => c
    | .q => d
    | .tmp => e
    | .sy => f
    | .sr => g
    | .c => h
    | .out => i

private def advanceTest (u : PC Slot Bool × Store) :=
  let v := step u
  (v.1,thaw (freeze v.2))

private theorem advanceTest_eq : advanceTest = step := by
  funext u
  exact Prod.ext rfl (by funext i; cases i <;> rfl)

private def checkGate (op : Op) (x y : Word) : Bool :=
  let n := time op x y
  let u := advanceTest^[n-1] ([gate op],start x y)
  let v := step u
  let expected := output (op.eval (value x) (value y)).bits
  !u.1.isEmpty && v.1.isEmpty && slots.all (fun i => v.2 i == expected i)

private def examples : List Word :=
  (List.range 10).map Nat.bits ++ [[false],[false,false],[true,false,false],
    [false,true,false],(31 : ℕ).bits,(32 : ℕ).bits,(127 : ℕ).bits]

#guard examples.all fun x => examples.all fun y =>
  [Op.add,.sub,.mul,.div,.mod].all fun op => checkGate op x y

end GraphCounts.While.Row
