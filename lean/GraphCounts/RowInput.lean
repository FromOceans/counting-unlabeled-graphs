import GraphCounts.RowLoop
import GraphCounts.WhileMove

/-! Canonicalize the second operand before the zero test. Even a
nonempty all-zero divisor gives quotient zero and remainder x. -/
namespace GraphCounts.While.Row
open Multi Binary Move

def start (x y : Word) := ready [] y x []

def prepare : Prog :=
  .seq ((pair Slot.y .sy (by decide)).lift (Move.move false))
    ((pair Slot.sy .y (by decide)).lift (Move.move true))

theorem prepare_exec (x y : Word) :
    Exec prepare (start x y) (start x (trim y)) (4*y.length+3) := by
  have h := reverse_exec y []
  rw [List.append_nil] at h
  rw [show 4*y.length+3 = 1+(2*y.length+1)+(2*y.length+1) by omega]
  refine Exec.seq (t := bank [] [] x [] [] y.reverse [] false)
    (Wiring.call _ h ?_ ?_) (Wiring.call _ (normalize_exec y) ?_ ?_)
  all_goals funext i; cases i <;> rfl

def enter : Prog := (pair Slot.r .input (by decide)).lift (Move.move false)

theorem enter_exec (x y : Word) :
    Exec enter (start x y) (ready x.reverse y [] []) (2*x.length+1) := by
  have h := reverse_exec x []
  rw [List.append_nil] at h
  unfold enter
  refine Wiring.call _ h ?_ ?_ <;> funext i <;> cases i <;> rfl

def compute (d : Bool) : Prog :=
  .branch (fun w => d && !(w .y).isSome) last (.seq enter (loop d))

def pairResult (d : Bool) (x y : Word) :=
  if d && y.isEmpty then ([],x) else result d x y

def computeTime (d : Bool) (x y : Word) :=
  if d && y.isEmpty then 2 else 2*x.length+ticks d x y+4

theorem compute_exec (d : Bool) (x y : Word) :
    let z := pairResult d x y
    Exec (compute d) (start x y) (ready [] y z.2 z.1) (computeTime d x y) := by
  have e : (!(column (start x y) 0 Slot.y).isSome) = y.isEmpty := by cases y <;> rfl
  simp only [pairResult,computeTime]
  split
  · next h =>
    exact Exec.yes (by rw [e,h]) (Exec.act (fun _ => idle) _)
  · next h =>
    rw [show 2*x.length+ticks d x y+4 =
      1+(1+(2*x.length+1)+(ticks d x y+1)) by omega]
    exact Exec.no (by rw [e]; simpa using h)
      (Exec.seq (enter_exec x y) (loop_exec d x y))

theorem pairResult_eq (d : Bool) (x y : Word) :
    pairResult d x (trim y) =
      if d then divide x (trim y) else ([],times x (trim y)) := by
  have e : trim (trim y) = trim y := by rw [trim_eq (trim y),trim_value,trim_eq]
  cases d <;> simp [pairResult,divide,e,result]

theorem pairResult_len (d : Bool) (x y : Word) :
    let z := pairResult d x y
    z.1.length ≤ x.length ∧ z.2.length ≤ 2*x.length+y.length := by
  simp only [pairResult]
  split
  · simp; omega
  · exact result_len d x y

theorem computeTime_le (d : Bool) (x y : Word) :
    computeTime d x y ≤ 2*x.length+8*(width x y)^2+3 := by
  have := loop_le d x y
  unfold computeTime
  split <;> omega

end GraphCounts.While.Row
