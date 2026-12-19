import GraphCounts.RowInput

/-! Remove both operands and all scratch data. A single scan reverses
the selected result while clearing two other stacks in parallel. -/
namespace GraphCounts.While.Row
open Multi Binary

def selectWord (quotient : Bool) (r q : Word) := if quotient then q else r

def drainBit (k : Bool) : Act Slot Bool := fun w i => match i with
  | .y | .r | .q => .pop
  | .tmp => save (if k then w .q else w .r)
  | _ => .idle

def pending : Test Slot Bool := fun w =>
  (w .y).isSome || (w .r).isSome || (w .q).isSome

def drain (k : Bool) : Prog := .loop pending (.act (drainBit k))

def depth (y r q : Word) := max y.length (max r.length q.length)

def buf (y r q t : Word) := bank [] y r q t [] [] false

theorem drainBit_eq (k : Bool) (y r q t : Word) :
    update (drainBit k (column (buf y r q t) 0)) (buf y r q t) =
      buf y.tail r.tail q.tail (pile (selectWord k r q) t) := by
  funext i; cases i <;> cases k <;> rfl

theorem pending_eq (y r q t : Word) :
    pending (column (buf y r q t) 0) = true ↔ 0 < depth y r q := by
  simp [pending,column,buf,bank,depth,or_assoc]

theorem drain_exec (k : Bool) (y r q t : Word) :
    Exec (drain k) (buf y r q t)
      (buf [] [] [] ((selectWord k r q).reverse ++ t)) (2*depth y r q+1) := by
  generalize e : depth y r q = n
  induction n generalizing y r q t with
  | zero =>
    unfold depth at e
    have a : y = [] := List.length_eq_zero_iff.mp (by omega)
    have b : r = [] := List.length_eq_zero_iff.mp (by omega)
    have c : q = [] := List.length_eq_zero_iff.mp (by omega)
    subst y r q
    cases k <;> exact Exec.stop (by rfl)
  | succ n ih =>
    have f := ih y.tail r.tail q.tail (pile (selectWord k r q) t)
      (by unfold depth at *; simp only [List.length_tail]; omega)
    have a : selectWord k r.tail q.tail = (selectWord k r q).tail := by cases k <;> rfl
    rw [a,pile_tail] at f
    have h := Exec.act (drainBit k) (buf y r q t)
    rw [drainBit_eq] at h
    rw [show 2*(n+1)+1 = 1+1+(2*n+1) by omega]
    exact Exec.more ((pending_eq _ _ _ _).mpr (by omega)) h f

def finish (k : Bool) : Prog :=
  .seq (drain k) ((Move.pair Slot.tmp .out (by decide)).lift (Move.move true))

def output (o : Word) : Store
  | .out => o
  | _ => []

def finishTime (k : Bool) (y r q : Word) :=
  2*depth y r q+2*(selectWord k r q).length+3

theorem finish_exec (k : Bool) (y r q : Word) :
    Exec (finish k) (ready [] y r q) (output (trim (selectWord k r q)))
      (finishTime k y r q) := by
  have h := drain_exec k y r q []
  rw [List.append_nil] at h
  rw [finishTime,show 2*depth y r q+2*(selectWord k r q).length+3 =
    1+(2*depth y r q+1)+(2*(selectWord k r q).length+1) by omega]
  refine Exec.seq h (Wiring.call _ (Move.normalize_exec _) ?_ ?_)
  all_goals funext i; cases i <;> rfl

theorem finishTime_le (k d : Bool) (x y : Word) :
    let z := pairResult d x y
    finishTime k y z.2 z.1 ≤ 8*x.length+4*y.length+3 := by
  have := pairResult_len d x y
  simp only [finishTime,depth,selectWord]
  split <;> omega

end GraphCounts.While.Row
